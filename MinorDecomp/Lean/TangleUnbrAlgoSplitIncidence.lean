module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitData

/-!
# Incidence labels through a stored chipping split

Lemma 11.4 keeps independent local graphs for the two resulting torsos.
The stored split leaves old adhesion lists unchanged and gives both new
half-edges the chip boundary. These facts identify the global vertex image
of every surviving edge, every moved edge, and both new boundary edges.
They follow from the existing split relation and its unchanged old pool.
-/

public section

namespace MinorDecomp

/-- The global vertex set of an old adhesion is unchanged by a split. -/
theorem connChipSplit_adhesion_old {G : HGraph ℕ ℕ} {S S' : SBDState} {t te : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hte : S.isActiveTE te) :
    ((S'.teAdhSlots te).map (fun a => S'.aVert.getD a 0)).toFinset =
      ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset := by
  have hSLL := (hV.adh_sll te hte).1
  have hHead := (hSp.adh_old te hte.2.1).1
  have hSLL' : ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S.teAdhSlots te) := by
    rw [hHead]
    exact (hSLL.mono_cap hSp.adhNext_ge).congr_nxt
      (fun a ha => (hSp.aPool_old a (hSLL.bounds a ha).2).2)
  have hSlots : S'.teAdhSlots te = S.teAdhSlots te :=
    (slotWalk_eq_of_validSLL hSLL' hSp.struct'.adhNext_le).symm
  rw [hSlots]
  apply congrArg List.toFinset
  exact List.map_congr_left (fun a ha => (hSp.aPool_old a (hSLL.bounds a ha).2).1)

private theorem split_source_degree {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut) :
    2 ≤ S.activeTree.degree ⟨t,hSp.t_lt,hSp.t_act⟩ := by
  by_contra hlt
  have hl := (hV.leaf_flag ⟨t,hSp.t_lt,hSp.t_act⟩).1.mpr (by wr_omega)
  have hi := hSp.t_int
  change S.nIsLeaf.getD t 0 = 1 at hl
  wr_omega

/-- Surviving parent-side edges keep their original global incidence
labels, even though the stored split may alter other arena arrays. -/
theorem connChipSplit_parent_incidence {G : HGraph ℕ ℕ} {S S' : SBDState} {t e : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (he : e ∈ S.torsoEdgeSet t) (hNot : e ∉ C) :
    (S'.hg.toHGraph.inc e).image (fun v => S'.vGlob.getD v 0) =
      (S.hg.toHGraph.inc e).image (fun v => S.vGlob.getD v 0) := by
  have hOld := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int he
  let h := S.eToH.getD e 0
  have hNot' : S.hTorsoE.getD h 0 ∉ C := by rwa [hOld.2.2]
  have hh : h ∈ S'.nodeHalfEdges t := (hSp.dll_t.2 h).mpr (Or.inr ⟨hOld.1,hNot'⟩)
  have hNewE : S'.hTorsoE.getD h 0 = e :=
    (hSp.arena_t_old_preserved h hOld.1 hNot').trans hOld.2.2
  have hNew := (hSp.arena_t h hh).2.2.1
  rw [hNewE,hSp.hEdge_old h hOld.2.1] at hNew
  have hAct := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hOld.1
  have hAdh := connChipSplit_adhesion_old hV hSp hAct.1.1
  have hOldImage := (hV.arena_edge_of_half ⟨t,hSp.t_lt,hSp.t_act⟩
    (split_source_degree hV hSp) h hOld.1).2.2
  rw [hOld.2.2] at hOldImage
  exact hNew.trans (hAdh.trans hOldImage.symm)

/-- The split's returned label of each moved edge has the source edge's
same original-vertex incidence set. -/
theorem connChipSplit_child_incidence {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    {i : ℕ} (hi : i < C.length) :
    (S'.hg.toHGraph.inc (mapOut.getD i 0)).image (fun v => S'.vGlob.getD v 0) =
      (S.hg.toHGraph.inc (C.getD i 0)).image (fun v => S.vGlob.getD v 0) := by
  have heC : C.getD i 0 ∈ C := by
    rw [List.getD_eq_getElem C 0 hi]
    exact List.getElem_mem hi
  have hOld := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int (hSp.C_sub _ heC)
  let h := S.eToH.getD (C.getD i 0) 0
  have hh : h ∈ S'.nodeHalfEdges S.nodeNext := (hSp.dll_tC.2 h).mpr
    (Or.inr ⟨hOld.1,by rwa [hOld.2.2]⟩)
  have hMap := (hSp.mapOut_spec i hi).1
  have hNew := (hSp.arena_tC h hh).2.2.1
  rw [← hMap,hSp.hEdge_old h hOld.2.1] at hNew
  have hAct := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hOld.1
  have hAdh := connChipSplit_adhesion_old hV hSp hAct.1.1
  have hOldImage := (hV.arena_edge_of_half ⟨t,hSp.t_lt,hSp.t_act⟩
    (split_source_degree hV hSp) h hOld.1).2.2
  rw [hOld.2.2] at hOldImage
  exact hNew.trans (hAdh.trans hOldImage.symm)

/-- Both new boundary edges have the old chip boundary's original vertex
image, as required by the two independent local contraction stores. -/
theorem connChipSplit_boundary_incidence {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}
    (hSp : IsSplitState S S' t C mapOut) :
    (S'.hg.toHGraph.inc (S'.hTorsoE.getD (2*S.teNext) 0)).image
        (fun v => S'.vGlob.getD v 0) =
      (S.hg.toHGraph.bd C.toFinset).image (fun v => S.vGlob.getD v 0) ∧
    (S'.hg.toHGraph.inc (S'.hTorsoE.getD (2*S.teNext+1) 0)).image
        (fun v => S'.vGlob.getD v 0) =
      (S.hg.toHGraph.bd C.toFinset).image (fun v => S.vGlob.getD v 0) := by
  have hpH : 2*S.teNext ∈ S'.nodeHalfEdges t := (hSp.dll_t.2 _).mpr (Or.inl rfl)
  have hcH : 2*S.teNext+1 ∈ S'.nodeHalfEdges S.nodeNext := (hSp.dll_tC.2 _).mpr (Or.inl rfl)
  have hp := (hSp.arena_t _ hpH).2.2.1
  have hc := (hSp.arena_tC _ hcH).2.2.1
  rw [hSp.hNew.2.2.2.2.1] at hp
  rw [hSp.hNew.2.2.2.2.2] at hc
  exact ⟨hp.trans hSp.adh_new.2.2.2.2.1,hc.trans hSp.adh_new.2.2.2.2.1⟩

end MinorDecomp
