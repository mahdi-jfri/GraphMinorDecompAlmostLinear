module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitData
public import MinorDecomp.Lean.TangleUnbrAlgoSplitLabels
public import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import Mathlib.Data.List.GetD
import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Split-edge, incidence, contraction, child-label, and parent-label lemmas for Lemma 11.4
-/

public section

namespace MinorDecomp

open HGraph
/-! ## SplitEdges -/

/-- The parent-side torso has exactly its surviving old edges and its new
boundary edge. -/
theorem connChipSplit_parent_edges {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}
    (hSp : IsSplitState S S' t C mapOut) :
    S'.torsoEdgeSet t = insert (S'.hTorsoE.getD (2*S.teNext) 0) (S.torsoEdgeSet t \ C.toFinset) := by
  ext e
  constructor
  · intro he
    obtain ⟨h,hh,hLabel⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rcases (hSp.dll_t.2 h).mp hh with rfl | ⟨hOld,hNot⟩
    · exact Finset.mem_insert.mpr (Or.inl hLabel.symm)
    · have hPres := hSp.arena_t_old_preserved h hOld hNot
      have hEq : S.hTorsoE.getD h 0 = e := hPres.symm.trans hLabel
      apply Finset.mem_insert_of_mem
      refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h,hOld,hEq⟩)
      · rw [← hEq,List.mem_toFinset]
        exact hNot
  · intro he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨2*S.teNext,(hSp.dll_t.2 _).mpr (Or.inl rfl),rfl⟩)
    · obtain ⟨h,hh,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp he).1)
      have hNot : S.hTorsoE.getD h 0 ∉ C := by
        intro hc
        exact (Finset.mem_sdiff.mp he).2 (List.mem_toFinset.mpr (hEq ▸ hc))
      have hNew : h ∈ S'.nodeHalfEdges t := (hSp.dll_t.2 h).mpr (Or.inr ⟨hh,hNot⟩)
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨h,hNew,(hSp.arena_t_old_preserved h hh hNot).trans hEq⟩)

/-- The child torso has exactly the returned moved-edge prefix and its new
boundary edge. Source validity identifies a moved edge's inverse half-edge. -/
theorem connChipSplit_child_edges {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length) :
    S'.torsoEdgeSet S.nodeNext = insert (S'.hTorsoE.getD (2*S.teNext+1) 0)
      (mapOut.take C.length).toFinset := by
  have hdeg : 2 ≤ S.activeTree.degree ⟨t,hSp.t_lt,hSp.t_act⟩ := by
    by_contra hlt
    have hl := (hV.leaf_flag ⟨t,hSp.t_lt,hSp.t_act⟩).1.mpr (by wr_omega)
    have hi := hSp.t_int
    change S.nIsLeaf.getD t 0 = 1 at hl
    wr_omega
  ext e
  constructor
  · intro he
    obtain ⟨h,hh,hLabel⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rcases (hSp.dll_tC.2 h).mp hh with rfl | ⟨hOld,hC⟩
    · exact Finset.mem_insert.mpr (Or.inl hLabel.symm)
    · obtain ⟨i,hi,hAt⟩ := List.mem_iff_getElem.mp hC
      have hGet : C.getD i 0 = S.hTorsoE.getD h 0 := by
        rwa [List.getD_eq_getElem C 0 hi]
      have hInverse := (hV.arena_edge_of_half ⟨t,hSp.t_lt,hSp.t_act⟩ hdeg h hOld).2.1
      have hMap : mapOut.getD i 0 = e := by
        rw [(hSp.mapOut_spec i hi).1,hGet,hInverse]
        exact hLabel
      apply Finset.mem_insert_of_mem
      apply List.mem_toFinset.mpr
      rw [← hMap,List.getD_eq_getElem mapOut 0 (lt_of_lt_of_le hi hLen)]
      exact hgOps_getElem_mem_take hi hLen
  · intro he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨2*S.teNext+1,(hSp.dll_tC.2 _).mpr (Or.inl rfl),rfl⟩)
    · obtain ⟨i,hi,hAt⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
      have hi' : i < C.length := lt_of_lt_of_le hi (List.length_take_le _ _)
      have hMap : mapOut.getD i 0 = e := by
        rw [List.getD_eq_getElem mapOut 0 (lt_of_lt_of_le hi' hLen)]
        simpa only [List.getElem_take] using hAt
      exact hMap ▸ (hSp.mapOut_spec i hi').2

/-! ## SplitIncidence -/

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

/-! ## SplitLabelsMath -/

private theorem take_succ_getD {A : List ℕ} {n : ℕ} (hn : n < A.length) :
    A.take (n+1) = A.take n ++ [A.getD n 0] := by
  rw [List.take_add_one,List.getElem?_eq_getElem hn,Option.toList_some,
    List.getD_eq_getElem A 0 hn]

private theorem prefix_getD_inj {A : List ℕ} {n i j : ℕ} (hn : n ≤ A.length)
    (hnd : (A.take n).Nodup) (hi : i < n) (hj : j < n)
    (heq : A.getD i 0 = A.getD j 0) : i = j := by
  have hLen : (A.take n).length = n := by rw [List.length_take,Nat.min_eq_left hn]
  have hget (k : ℕ) (hk : k < n) : (A.take n).getD k 0 = A.getD k 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hLen]; exact hk),
      List.getD_eq_getElem A 0 (lt_of_lt_of_le hk hn)]
    exact List.getElem_take
  apply connChipCopy_getD_injOn hnd
    (Finset.mem_range.mpr (by rw [hLen]; exact hi))
    (Finset.mem_range.mpr (by rw [hLen]; exact hj))
  dsimp only
  rwa [hget i hi,hget j hj]

/-- Reverse entries outside the moved prefix retain their old values. -/
theorem connChipSplitInversePrefix_getD_of_not_mem {R A : List ℕ} {n v : ℕ}
    (hn : n ≤ A.length) (hv : v ∉ A.take n) :
    (connChipSplitInversePrefix R A n).getD v 0 = R.getD v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < A.length := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    rw [take_succ_getD hn',List.mem_append,not_or] at hv
    have hne : A.getD n 0 ≠ v := fun h => hv.2 (by simp only [List.mem_singleton]; exact h.symm)
    rw [connChipSplitInversePrefix,hg_getD_set_ne hne]
    exact ih (Nat.le_trans (Nat.le_succ n) hn) hv.1

/-- For a duplicate-free moved prefix, each reverse lookup gives the
consecutive local edge index assigned by child copying. -/
theorem connChipSplitInversePrefix_getD {R A : List ℕ} {n i : ℕ}
    (hn : n ≤ A.length) (hnd : (A.take n).Nodup)
    (hidx : ∀ j < n, A.getD j 0 < R.length) (hi : i < n) :
    (connChipSplitInversePrefix R A n).getD (A.getD i 0) 0 = i := by
  induction n generalizing i with
  | zero => wr_omega
  | succ n ih =>
    by_cases hieq : i = n
    · subst i
      rw [connChipSplitInversePrefix,hg_getD_set_self]
      rw [connChipSplitInversePrefix_length]
      exact hidx n (Nat.lt_succ_self n)
    · have hi' : i < n := by wr_omega
      have hne : A.getD n 0 ≠ A.getD i 0 := fun heq => hieq
        (prefix_getD_inj hn hnd (Nat.lt_succ_self n) hi heq).symm
      rw [connChipSplitInversePrefix,hg_getD_set_ne hne]
      have hndTake : ((A.take (n+1)).take n).Nodup := hnd.take
      have hnd' : (A.take n).Nodup := by
        simpa only [List.take_take,Nat.min_eq_left (Nat.le_succ n)] using hndTake
      exact ih (Nat.le_trans (Nat.le_succ n) hn) hnd'
        (fun j hj => hidx j (Nat.lt_succ_of_lt hj)) hi'

/-- Installing the two boundary labels makes the child's boundary reverse
lookup equal to its new local edge index. -/
theorem connChipSplitLabels_child_reverse {R A : List ℕ} {n pLocal pArena cArena : ℕ}
    (hc : cArena < R.length) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD cArena 0 = n := by
  apply hg_getD_set_self
  rwa [List.length_set,connChipSplitInversePrefix_length]

/-- The remaining torso's new boundary reverse lookup survives the child's
boundary write because the two arena IDs are distinct. -/
theorem connChipSplitLabels_parent_reverse {R A : List ℕ} {n pLocal pArena cArena : ℕ}
    (hp : pArena < R.length) (hne : cArena ≠ pArena) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD pArena 0 = pLocal := by
  rw [hg_getD_set_ne hne]
  apply hg_getD_set_self
  rwa [connChipSplitInversePrefix_length]

/-- Neither new boundary write changes the reverse lookup of a moved edge
whose arena ID differs from both boundary IDs. -/
theorem connChipSplitLabels_moved_reverse {R A : List ℕ} {n i pLocal pArena cArena : ℕ}
    (hn : n ≤ A.length) (hnd : (A.take n).Nodup)
    (hidx : ∀ j < n, A.getD j 0 < R.length) (hi : i < n)
    (hp : pArena ≠ A.getD i 0) (hc : cArena ≠ A.getD i 0) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD (A.getD i 0) 0 = i := by
  rw [hg_getD_set_ne hc,hg_getD_set_ne hp]
  exact connChipSplitInversePrefix_getD hn hnd hidx hi

/-- Old reverse labels outside the moved prefix and both new boundary IDs
are unchanged by the complete split-label update. -/
theorem connChipSplitLabels_old_reverse {R A : List ℕ} {n v pLocal pArena cArena : ℕ}
    (hn : n ≤ A.length) (hv : v ∉ A.take n) (hp : pArena ≠ v) (hc : cArena ≠ v) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD v 0 = R.getD v 0 := by
  rw [hg_getD_set_ne hc,hg_getD_set_ne hp]
  exact connChipSplitInversePrefix_getD_of_not_mem hn hv

/-- The child's old-edge prefix has precisely the arena labels returned by
the stored split, and the appended boundary write leaves that prefix intact. -/
theorem connChipSplitLabels_child_forward {A D : List ℕ} {n i cArena : ℕ}
    (hn : n ≤ A.length) (hi : i < n) :
    ((A.take n ++ D.drop n).set n cArena).getD i 0 = A.getD i 0 := by
  rw [hg_getD_set_ne (Nat.ne_of_gt hi)]
  have hi' : i < (A.take n).length := by rw [List.length_take,Nat.min_eq_left hn]; exact hi
  rw [List.getD_append _ _ _ _ hi',List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem A 0 (lt_of_lt_of_le hi hn)]
  exact List.getElem_take

/-- The child's next local edge holds its new arena boundary ID. -/
theorem connChipSplitLabels_child_boundary {A D : List ℕ} {n cArena : ℕ}
    (hn : n ≤ A.length) (hD : n < D.length) :
    ((A.take n ++ D.drop n).set n cArena).getD n 0 = cArena := by
  apply hg_getD_set_self
  simp only [List.length_append,List.length_take,Nat.min_eq_left hn,List.length_drop]
  wr_omega

/-! ## ContractMath -/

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

/-! ## ChildData -/

/-- The actual arrays returned by complement copying prove Claim 1's
unbreakability and rank bounds for the new child torso. -/
theorem connChipChild_properties {G K : HGraph ℕ ℕ} {C vs : List ℕ} {n s k r : ℕ}
    (hC : C.Nodup) (hSub : C.toFinset ⊆ G.edges)
    (hK : K.edges = Finset.range (C.length+1))
    (hv : (vs.take n).Nodup) (hvlen : n ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ v ∈ K.inc e, v < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi))
    (hbd : (K.inc C.length).image (fun j => vs.getD j 0) = G.bd C.toFinset)
    (hun : G.IsUnbreakable s k) (hr : G.rank ≤ r) (hBoundary : G.lam C.toFinset ≤ r) :
    K.IsUnbreakable s k ∧ K.rank ≤ r := by
  let em : ℕ → Option ℕ := fun i => if i < C.length then some (C.getD i 0) else none
  have hOldImage : (Finset.range C.length).image em = C.toFinset.image some := by
    rw [← connChipCopy_getD_image C,Finset.image_image]
    apply Finset.image_congr
    intro i hi
    exact ite_eq_left (Finset.mem_range.mp hi)
  have hImage : K.edges.image em = (G.contractSet (G.compl C.toFinset)).edges := by
    rw [hK,Finset.range_add_one,Finset.image_insert,hOldImage]
    have hRemain : G.edges \ G.compl C.toFinset = C.toFinset := G.compl_compl hSub
    simp only [em,lt_self_iff_false,ite_false,HGraph.contractSet,hRemain]
  have hiC := connChipCopy_getD_injOn hC
  have hInj : Set.InjOn em K.edges := by
    intro i hi j hj heq
    have hi' : i < C.length+1 := by simpa only [Finset.mem_coe,hK,Finset.mem_range] using hi
    have hj' : j < C.length+1 := by simpa only [Finset.mem_coe,hK,Finset.mem_range] using hj
    by_cases hiOld : i < C.length
    · by_cases hjOld : j < C.length
      · apply hiC (Finset.mem_range.mpr hiOld) (Finset.mem_range.mpr hjOld)
        exact Option.some.inj (by simpa only [em,ite_eq_left hiOld,ite_eq_left hjOld] using heq)
      · simp only [em,ite_eq_left hiOld,ite_eq_right hjOld] at heq
        contradiction
    · by_cases hjOld : j < C.length
      · simp only [em,ite_eq_right hiOld,ite_eq_left hjOld] at heq
        contradiction
      · omega
  have hInc : ∀ e ∈ K.edges,
      (K.inc e).image (fun j => vs.getD j 0) =
        (G.contractSet (G.compl C.toFinset)).inc (em e) := by
    intro e he
    by_cases hi : e < C.length
    · simpa only [em,ite_eq_left hi,HGraph.contractSet,List.getD_eq_getElem C 0 hi] using hinc e hi
    · have he' : e < C.length+1 := by rwa [hK,Finset.mem_range] at he
      have heq : e = C.length := by omega
      subst e
      simpa only [em,lt_self_iff_false,ite_false,HGraph.contractSet,G.bd_compl] using hbd
  have hVertices := connChipCopy_vertex_injOn hv hvlen hverts
  have hun' := hun.contractSet (G.compl_subset C.toFinset)
  have hr' := connChipContract_rank_le (C := G.compl C.toFinset) hr
    (by simpa only [G.lam_compl] using hBoundary)
  exact ⟨connChipCopy_isUnbreakable hImage hInj hVertices hInc hun',
    (connChipCopy_rank_le hImage hVertices hInc).trans hr'⟩

/-! ## ChildLabels -/

/-- The child forward and reverse arrays returned by label maintenance give
a bijective edge correspondence with the new stored torso. -/
theorem connChipChild_forward_labels {G H : HGraph ℕ ℕ} {S S' : SBDState}
    {t parentLocal : ℕ} {C mapOut D R : List ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length) (hD : C.length < D.length)
    (hR : S'.hg.capE ≤ R.length) (hH : H.edges = Finset.range (C.length+1)) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    let c := S'.hTorsoE.getD (2*S.teNext+1) 0
    let forward := (mapOut.take C.length ++ D.drop C.length).set C.length c
    let reverse := ((connChipSplitInversePrefix R mapOut C.length).set p parentLocal).set c C.length
    H.edges.image (fun e => forward.getD e 0) = S'.torsoEdgeSet S.nodeNext ∧
      Set.InjOn (fun e => forward.getD e 0) H.edges ∧
      ∀ e ∈ H.edges, reverse.getD (forward.getD e 0) 0 = e := by
  dsimp only
  let forward := (mapOut.take C.length ++ D.drop C.length).set C.length
    (S'.hTorsoE.getD (2*S.teNext+1) 0)
  let reverse := ((connChipSplitInversePrefix R mapOut C.length).set
    (S'.hTorsoE.getD (2*S.teNext) 0) parentLocal).set
    (S'.hTorsoE.getD (2*S.teNext+1) 0) C.length
  have hTakeLen : (mapOut.take C.length).length = C.length := by
    rw [List.length_take,Nat.min_eq_left hLen]
  have hPrefixImage : (Finset.range C.length).image (fun i => forward.getD i 0) =
      (mapOut.take C.length).toFinset := by
    rw [← connChipCopy_getD_image (mapOut.take C.length),hTakeLen]
    apply Finset.image_congr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only [forward]
    rw [connChipSplitLabels_child_forward hLen hi',
      List.getD_eq_getElem (mapOut.take C.length) 0 (by rw [hTakeLen]; exact hi'),
      List.getD_eq_getElem mapOut 0 (lt_of_lt_of_le hi' hLen)]
    exact List.getElem_take.symm
  have hImage : H.edges.image (fun i => forward.getD i 0) = S'.torsoEdgeSet S.nodeNext := by
    rw [hH,Finset.range_add_one,Finset.image_insert]
    have hBoundary : forward.getD C.length 0 = S'.hTorsoE.getD (2*S.teNext+1) 0 :=
      connChipSplitLabels_child_boundary hLen hD
    rw [hBoundary,hPrefixImage]
    exact (connChipSplit_child_edges hV hSp hLen).symm
  have hNodup := connChipSplit_moved_nodup hV hSp hLen
  have hBounds : ∀ i < C.length, mapOut.getD i 0 < R.length := by
    intro i hi
    exact (connChipSplit_moved_labels hV hSp hi).1.trans_le hR
  have hChildBound := (connChipSplit_boundary_labels hSp).2.1.trans_le hR
  have hLeftInverse : ∀ i < C.length+1, reverse.getD (forward.getD i 0) 0 = i := by
    intro i hi
    by_cases hi' : i < C.length
    · have hFresh := connChipSplit_moved_labels hV hSp hi'
      change _ = i
      rw [show forward.getD i 0 = mapOut.getD i 0 from connChipSplitLabels_child_forward hLen hi']
      exact connChipSplitLabels_moved_reverse hLen hNodup hBounds hi' hFresh.2.1 hFresh.2.2
    · have hEq : i = C.length := by wr_omega
      subst i
      rw [show forward.getD C.length 0 = S'.hTorsoE.getD (2*S.teNext+1) 0 from
        connChipSplitLabels_child_boundary hLen hD]
      exact connChipSplitLabels_child_reverse hChildBound
  refine ⟨hImage,?_,?_⟩
  · intro a ha b hb heq
    have ha' : a < C.length+1 := by simpa only [Finset.mem_coe,hH,Finset.mem_range] using ha
    have hb' : b < C.length+1 := by simpa only [Finset.mem_coe,hH,Finset.mem_range] using hb
    calc a = reverse.getD (forward.getD a 0) 0 := (hLeftInverse a ha').symm
         _ = reverse.getD (forward.getD b 0) 0 := congrArg (fun e => reverse.getD e 0) heq
         _ = b := hLeftInverse b hb'
  · intro e he
    have hi : e < C.length+1 := by rwa [hH,Finset.mem_range] at he
    exact hLeftInverse e hi

/-! ## ParentLabels -/

/-- The actual one-cell parent-label update matches exactly the contracted
local graph and the remaining torso produced by the stored split. -/
theorem connChipParent_forward_labels {G K T : HGraph ℕ ℕ} {S S' : SBDState}
    {t eNew : ℕ} {C mapOut F : List ℕ} {A : Finset ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hEdges : K.edges.image (fun e => F.getD e 0) = S.torsoEdgeSet t)
    (hInj : Set.InjOn (fun e => F.getD e 0) K.edges)
    (hA : A ⊆ K.edges) (hArena : A.image (fun e => F.getD e 0) = C.toFinset)
    (hNew : eNew ∉ K.edges) (hIndex : eNew < F.length)
    (hT : T.edges = insert eNew (K.edges \ A)) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    T.edges.image (fun e => (F.set eNew p).getD e 0) = S'.torsoEdgeSet t ∧
      Set.InjOn (fun e => (F.set eNew p).getD e 0) T.edges := by
  dsimp only
  have hSelf := hg_getD_set_self (x := S'.hTorsoE.getD (2*S.teNext) 0) hIndex
  have hKeep (e : ℕ) (he : e ∈ K.edges \ A) :
      (F.set eNew (S'.hTorsoE.getD (2*S.teNext) 0)).getD e 0 = F.getD e 0 := by
    have hne : eNew ≠ e := fun hEq => hNew (hEq.symm ▸ (Finset.mem_sdiff.mp he).1)
    exact hg_getD_set_ne hne
  have hSurv : (K.edges \ A).image (fun e => F.getD e 0) = S.torsoEdgeSet t \ C.toFinset := by
    rw [Finset.image_sdiff_of_injOn hInj hA,hEdges,hArena]
  have hImageKeep : (K.edges \ A).image
      (fun e => (F.set eNew (S'.hTorsoE.getD (2*S.teNext) 0)).getD e 0) =
      (K.edges \ A).image (fun e => F.getD e 0) := Finset.image_congr hKeep
  have hFresh (e : ℕ) (he : e ∈ K.edges \ A) :
      S'.hTorsoE.getD (2*S.teNext) 0 ≠ F.getD e 0 := by
    have heArena : F.getD e 0 ∈ S.torsoEdgeSet t \ C.toFinset :=
      hSurv ▸ Finset.mem_image_of_mem (fun e => F.getD e 0) he
    exact (connChipSplit_boundary_ne_survivor hV hSp (Finset.mem_sdiff.mp heArena).1
      (fun hc => (Finset.mem_sdiff.mp heArena).2 (List.mem_toFinset.mpr hc))).1
  constructor
  · rw [hT,Finset.image_insert]
    rw [hSelf,hImageKeep,hSurv,connChipSplit_parent_edges hSp]
  · intro a ha b hb heq
    have ha' : a = eNew ∨ a ∈ K.edges \ A := by
      change a ∈ T.edges at ha
      rw [hT] at ha
      exact Finset.mem_insert.mp ha
    have hb' : b = eNew ∨ b ∈ K.edges \ A := by
      change b ∈ T.edges at hb
      rw [hT] at hb
      exact Finset.mem_insert.mp hb
    dsimp only at heq
    rcases ha' with rfl | haOld
    · rcases hb' with rfl | hbOld
      · rfl
      · rw [hSelf,hKeep b hbOld] at heq
        exact (hFresh b hbOld heq).elim
    · rcases hb' with rfl | hbOld
      · rw [hKeep a haOld,hSelf] at heq
        exact (hFresh a haOld heq.symm).elim
      · rw [hKeep a haOld,hKeep b hbOld] at heq
        exact hInj (Finset.mem_sdiff.mp haOld).1 (Finset.mem_sdiff.mp hbOld).1 heq

/-- The unchanged parent vertex labels and one updated edge label retain
the full incidence correspondence after both local contraction and stored
splitting. -/
theorem connChipParent_incidence_labels {G K T : HGraph ℕ ℕ} {S S' : SBDState}
    {eNew : ℕ} {C mapOut F : List ℕ} {A : Finset ℕ} {vm : ℕ → ℕ}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    (hSp : IsSplitState S S' tN.val C mapOut)
    (hEdges : K.edges.image (fun e => F.getD e 0) = S.torsoEdgeSet tN.val)
    (hInj : Set.InjOn (fun e => F.getD e 0) K.edges) (hVM : Set.InjOn vm K.verts)
    (hInc : ∀ e ∈ K.edges, (K.inc e).image vm =
      (S.hg.toHGraph.inc (F.getD e 0)).image (fun v => S.vGlob.getD v 0))
    (hA : A ⊆ K.edges) (hArena : A.image (fun e => F.getD e 0) = C.toFinset)
    (hNew : eNew ∉ K.edges) (hIndex : eNew < F.length)
    (hT : T.edges = insert eNew (K.edges \ A)) (hTNew : T.inc eNew = K.bd A)
    (hTOld : ∀ e ∈ K.edges \ A, T.inc e = K.inc e) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    Set.InjOn vm T.verts ∧
      ∀ e ∈ T.edges, (T.inc e).image vm =
        (S'.hg.toHGraph.inc ((F.set eNew p).getD e 0)).image (fun v => S'.vGlob.getD v 0) := by
  dsimp only
  have hVertices := connChipContract_verts_subset hT hTNew hTOld
  refine ⟨hVM.mono (Finset.coe_subset.mpr hVertices),?_⟩
  intro e he
  rw [hT] at he
  rcases Finset.mem_insert.mp he with rfl | he
  · rw [hg_getD_set_self hIndex,hTNew]
    have hBoundary := connChipLocal_boundary_image hVA ht hEdges hInj hVM hInc hA
    rw [hArena] at hBoundary
    exact hBoundary.trans (connChipSplit_boundary_incidence hSp).1.symm
  · have heOld := (Finset.mem_sdiff.mp he).1
    have hNe : eNew ≠ e := fun hEq => hNew (hEq.symm ▸ heOld)
    rw [hg_getD_set_ne hNe,hTOld e he]
    have hSurv : (K.edges \ A).image (fun e => F.getD e 0) =
        S.torsoEdgeSet tN.val \ C.toFinset := by
      rw [Finset.image_sdiff_of_injOn hInj hA,hEdges,hArena]
    have heArena := Finset.mem_sdiff.mp
      (hSurv ▸ Finset.mem_image_of_mem (fun e => F.getD e 0) he)
    exact (hInc e heOld).trans (connChipSplit_parent_incidence hVA.1 hSp heArena.1
      (fun hc => heArena.2 (List.mem_toFinset.mpr hc))).symm

end MinorDecomp
