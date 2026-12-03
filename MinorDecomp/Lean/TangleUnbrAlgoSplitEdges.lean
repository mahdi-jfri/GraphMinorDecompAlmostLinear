module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitData
import Mathlib.Data.List.GetD

/-!
# Edge sets on the two sides of a stored chipping split

The remaining torso keeps the old edges outside the chip and gains its
boundary edge. The child torso has the moved-edge prefix returned by the
split and its own boundary edge. These equalities follow from the two
half-edge lists and connect the local forward-label arrays to the stored
split, without assuming particular fresh arena IDs.
-/

public section

namespace MinorDecomp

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

end MinorDecomp
