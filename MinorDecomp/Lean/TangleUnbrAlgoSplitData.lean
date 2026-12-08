module

public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Arena labels returned by the stored chipping split

The chipping loop reads its two new boundary labels from the split's new
half-edges. It does not assume a stronger allocation-ID contract for the
split. Its existing postcondition proves that the moved labels are distinct
and avoid both boundary labels. The same facts justify the reverse-label
writes and queue entries for the new child torso.
-/

public section

namespace MinorDecomp

/-- A torso edge's inverse arena map gives its own incident half-edge. -/
theorem connChipTorso_half {G : HGraph ℕ ℕ} {S : SBDState} {t e : ℕ}
    (hV : S.Valid G) (ht : t < S.capN) (ha : S.nActive.getD t 0 = 1)
    (hi : S.nIsLeaf.getD t 0 = 0) (he : e ∈ S.torsoEdgeSet t) :
    S.eToH.getD e 0 ∈ S.nodeHalfEdges t ∧ S.eToH.getD e 0 < 2*S.teNext ∧
      S.hTorsoE.getD (S.eToH.getD e 0) 0 = e := by
  let tN : S.ActiveNode := ⟨t,ht,ha⟩
  have hdeg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt
    have hl := (hV.leaf_flag tN).1.mpr (by wr_omega)
    change S.nIsLeaf.getD t 0 = 1 at hl
    wr_omega
  simp only [SBDState.torsoEdgeSet,List.mem_toFinset,List.mem_map] at he
  obtain ⟨h,hh,rfl⟩ := he
  have hArena := hV.arena_edge_of_half tN hdeg h hh
  rw [hArena.2.1]
  exact ⟨hh,((hV.node_dll t ht ha).1.bounds h hh).2,rfl⟩

/-- Both boundary labels can be read from the new half-edges. Their inverse
maps are distinct, so they are distinct active arena edges. -/
theorem connChipSplit_boundary_labels {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}
    (hSp : IsSplitState S S' t C mapOut) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    let c := S'.hTorsoE.getD (2*S.teNext+1) 0
    p < S'.hg.capE ∧ c < S'.hg.capE ∧ p ≠ c ∧
      S'.eToH.getD p 0 = 2*S.teNext ∧ S'.eToH.getD c 0 = 2*S.teNext+1 := by
  have hpH : 2*S.teNext ∈ S'.nodeHalfEdges t := hSp.dll_t.2 _ |>.mpr (Or.inl rfl)
  have hcH : 2*S.teNext+1 ∈ S'.nodeHalfEdges S.nodeNext := hSp.dll_tC.2 _ |>.mpr (Or.inl rfl)
  have hp := hSp.arena_t _ hpH
  have hc := hSp.arena_tC _ hcH
  have hpBound := (hSp.struct'.hg_valid.mem_edges_iff.mp hp.1).1.trans_le hSp.struct'.hg_valid.edgeNext_le
  have hcBound := (hSp.struct'.hg_valid.mem_edges_iff.mp hc.1).1.trans_le hSp.struct'.hg_valid.edgeNext_le
  refine ⟨hpBound,hcBound,?_,hp.2.1,hc.2.1⟩
  intro heq
  have hv := congrArg (fun e => S'.eToH.getD e 0) heq
  rw [hp.2.1,hc.2.1] at hv
  wr_omega

/-- Each returned moved-edge label has the same half-edge as its source,
which lies below both newly allocated boundary half-edges. -/
theorem connChipSplit_moved_arena {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    {i : ℕ} (hi : i < C.length) :
    mapOut.getD i 0 ∈ S'.hg.toHGraph.edges ∧
      S'.eToH.getD (mapOut.getD i 0) 0 = S.eToH.getD (C.getD i 0) 0 ∧
      S.eToH.getD (C.getD i 0) 0 < 2*S.teNext := by
  have heC : C.getD i 0 ∈ C := by
    rw [List.getD_eq_getElem C 0 hi]
    exact List.getElem_mem hi
  have hOld := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int (hSp.C_sub _ heC)
  have hh : S.eToH.getD (C.getD i 0) 0 ∈ S'.nodeHalfEdges S.nodeNext :=
    (hSp.dll_tC.2 _).mpr (Or.inr ⟨hOld.1,by rwa [hOld.2.2]⟩)
  have hArena := hSp.arena_tC _ hh
  have hMap := hSp.mapOut_spec i hi
  rw [hMap.1]
  exact ⟨hArena.1,hArena.2.1,hOld.2.1⟩

/-- The moved labels fit the reverse-label arena and avoid both newly read
boundary labels. These are the pointwise preconditions of the label update. -/
theorem connChipSplit_moved_labels {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    {i : ℕ} (hi : i < C.length) :
    mapOut.getD i 0 < S'.hg.capE ∧
      S'.hTorsoE.getD (2*S.teNext) 0 ≠ mapOut.getD i 0 ∧
      S'.hTorsoE.getD (2*S.teNext+1) 0 ≠ mapOut.getD i 0 := by
  have hm := connChipSplit_moved_arena hV hSp hi
  have hb := connChipSplit_boundary_labels hSp
  refine ⟨(hSp.struct'.hg_valid.mem_edges_iff.mp hm.1).1.trans_le
    hSp.struct'.hg_valid.edgeNext_le,?_,?_⟩
  · intro heq
    have hv := congrArg (fun e => S'.eToH.getD e 0) heq
    rw [hb.2.2.2.1,hm.2.1] at hv
    have := hm.2.2
    wr_omega
  · intro heq
    have hv := congrArg (fun e => S'.eToH.getD e 0) heq
    rw [hb.2.2.2.2,hm.2.1] at hv
    have := hm.2.2
    wr_omega

/-- The new boundary labels differ from every surviving old parent edge.
Their inverse half-edges are new, whereas the survivor keeps an old one. -/
theorem connChipSplit_boundary_ne_survivor {G : HGraph ℕ ℕ} {S S' : SBDState} {t e : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (he : e ∈ S.torsoEdgeSet t) (hNot : e ∉ C) :
    S'.hTorsoE.getD (2*S.teNext) 0 ≠ e ∧ S'.hTorsoE.getD (2*S.teNext+1) 0 ≠ e := by
  have hOld := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int he
  have hNot' : S.hTorsoE.getD (S.eToH.getD e 0) 0 ∉ C := by rwa [hOld.2.2]
  have hh := (hSp.dll_t.2 _).mpr (Or.inr ⟨hOld.1,hNot'⟩)
  have hNewE := (hSp.arena_t_old_preserved _ hOld.1 hNot').trans hOld.2.2
  have hInv := (hSp.arena_t _ hh).2.1
  rw [hNewE] at hInv
  have hb := connChipSplit_boundary_labels hSp
  constructor
  · intro heq
    have hEq := congrArg (fun e => S'.eToH.getD e 0) heq
    rw [hb.2.2.2.1,hInv] at hEq
    have hlt := hOld.2.1
    wr_omega
  · intro heq
    have hEq := congrArg (fun e => S'.eToH.getD e 0) heq
    rw [hb.2.2.2.2,hInv] at hEq
    have hlt := hOld.2.1
    wr_omega

/-- A surviving parent edge keeps its inverse half-edge after the split. -/
theorem connChipSplit_survivor_inverse {G : HGraph ℕ ℕ} {S S' : SBDState} {t e : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (he : e ∈ S.torsoEdgeSet t) (hNot : e ∉ C) :
    S'.eToH.getD e 0 = S.eToH.getD e 0 := by
  have hOld := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int he
  have hNot' : S.hTorsoE.getD (S.eToH.getD e 0) 0 ∉ C := by rwa [hOld.2.2]
  have hh := (hSp.dll_t.2 _).mpr (Or.inr ⟨hOld.1,hNot'⟩)
  have hNewE := (hSp.arena_t_old_preserved _ hOld.1 hNot').trans hOld.2.2
  have hInv := (hSp.arena_t _ hh).2.1
  rwa [hNewE] at hInv

/-- No moved arena label equals a surviving parent label: their inverse
half-edges identify distinct source edges. -/
theorem connChipSplit_survivor_not_moved {G : HGraph ℕ ℕ} {S S' : SBDState} {t e : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length) (he : e ∈ S.torsoEdgeSet t) (hNot : e ∉ C) :
    e ∉ mapOut.take C.length := by
  intro hm
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hm
  have hiC : i < C.length := by
    simpa only [List.length_take,Nat.min_eq_left hLen] using hi
  have hEq' : mapOut.getD i 0 = e := by
    rw [List.getElem_take] at hEq
    simpa only [List.getElem_eq_getD 0] using hEq
  have hMoved := connChipSplit_moved_arena hV hSp hiC
  have hSurv := connChipSplit_survivor_inverse hV hSp he hNot
  have hHalf : S.eToH.getD (C.getD i 0) 0 = S.eToH.getD e 0 := by
    rw [← hMoved.2.1,hEq',hSurv]
  have hMem : C.getD i 0 ∈ C := by
    rw [List.getD_eq_getElem C 0 hiC]
    exact List.getElem_mem hiC
  have hOldC := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int (hSp.C_sub _ hMem)
  have hOldE := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int he
  have hValue := congrArg (fun h => S.hTorsoE.getD h 0) hHalf
  rw [hOldC.2.2,hOldE.2.2] at hValue
  exact hNot (hValue ▸ hMem)

/-- The used prefix returned by the split has no repeated arena label. This
follows from the source chip's distinct edges and the preserved half-edge
inverse map, rather than an extra assumption about the split procedure. -/
theorem connChipSplit_moved_nodup {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length) : (mapOut.take C.length).Nodup := by
  have hTakeLen : (mapOut.take C.length).length = C.length := by
    rw [List.length_take,Nat.min_eq_left hLen]
  have hCmem (k : ℕ) (hk : k < C.length) : C.getD k 0 ∈ C := by
    rw [List.getD_eq_getElem C 0 hk]
    exact List.getElem_mem hk
  apply List.nodup_iff_injective_getElem.mpr
  intro i j heq
  have hi : i.val < C.length := by simpa only [hTakeLen] using i.isLt
  have hj : j.val < C.length := by simpa only [hTakeLen] using j.isLt
  have hEqFull : mapOut[i.val]'(lt_of_lt_of_le hi hLen) =
      mapOut[j.val]'(lt_of_lt_of_le hj hLen) := by
    simpa only [Fin.getElem_fin,List.getElem_take] using heq
  have hEq : mapOut.getD i.val 0 = mapOut.getD j.val 0 := by
    simpa only [List.getElem_eq_getD 0] using hEqFull
  have hmI := connChipSplit_moved_arena hV hSp hi
  have hmJ := connChipSplit_moved_arena hV hSp hj
  have hHalf : S.eToH.getD (C.getD i.val 0) 0 = S.eToH.getD (C.getD j.val 0) 0 := by
    rw [← hmI.2.1,← hmJ.2.1,hEq]
  have hOldI := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int (hSp.C_sub _ (hCmem _ hi))
  have hOldJ := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int (hSp.C_sub _ (hCmem _ hj))
  have hValue := congrArg (fun h => S.hTorsoE.getD h 0) hHalf
  rw [hOldI.2.2,hOldJ.2.2] at hValue
  apply Fin.ext
  exact connChipCopy_getD_injOn hSp.C_nd (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hValue

end MinorDecomp
