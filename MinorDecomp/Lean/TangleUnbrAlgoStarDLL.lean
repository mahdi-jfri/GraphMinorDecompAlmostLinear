module

public import MinorDecomp.Lean.TangleUnbrAlgoStarResult
import MinorDecomp.Lean.TDToSBDStarFin
import MinorDecomp.Lean.SBDContractHelpers

/-!
# Half-edge lists of the stored initial star

The center's half-edge list is the even half-edges in source-edge order.
Each leaf has a singleton list containing its odd half-edge. Their links
are the affine patterns written by the reused star-array builder. The
zeroed input links terminate the lists at their ends.
-/

public section

namespace MinorDecomp

private theorem center_getElem {m i : ℕ}
    (hi : i < ((List.range m).map (fun e => 2*(e+1))).length) :
    ((List.range m).map (fun e => 2*(e+1)))[i] = 2*(i+1) := by
  simp only [List.getElem_map,List.getElem_range]

/-- The center's stored half-edge DLL lists precisely the even half-edges. -/
theorem ConnChipStarInitIn.result_centerDLL {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroN : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    ValidDLL ((x.result q).nEdgeHead.getD 0 0) (x.result q).hPrev (x.result q).hNext
      (2*(x.loop.m+1)) ((List.range x.loop.m).map (fun e => 2*(e+1))) := by
  rw [x.result_eq h]
  change ValidDLL ((affList x.loop.S.nEdgeHead 1 1 2 3 x.edgeLabels.length).set 0 2 |>.getD 0 0)
    (affList x.loop.S.hPrev 2 4 2 2 (x.edgeLabels.length-1))
    (affList x.loop.S.hNext 2 2 2 4 (x.edgeLabels.length-1)) _ _
  rw [getD_set_eq (by rw [length_affList,hS.len_nEdgeHead]; wr_omega),hlabels,hzeroP,hzeroN]
  have hl : ((List.range x.loop.m).map (fun e => 2*(e+1))).length = x.loop.m := by simp
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact List.Nodup.map (fun a b hab => by wr_omega) List.nodup_range
  · intro s hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    have he' := List.mem_range.mp he
    wr_omega
  · rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_eq_getElem (by wr_omega),
      Option.getD_some,center_getElem]
  · intro i hi
    rw [center_getElem,center_getElem]
    rw [getD_affList_hit (i := i) (by wr_omega) (by wr_omega) (by wr_omega) (by simp; wr_omega)]
    ring
  · intro hne
    rw [List.getLast_eq_getElem,center_getElem]
    rw [getD_affList_miss (by intro i hi; wr_omega),getD_replicate_zero]
  · intro hne
    rw [List.head_eq_getElem,center_getElem]
    rw [getD_affList_miss (by intro i hi; wr_omega),getD_replicate_zero]
  · intro i hi
    rw [center_getElem,center_getElem]
    rw [getD_affList_hit (i := i) (by wr_omega) (by wr_omega) (by wr_omega) (by simp; wr_omega)]
    ring

/-- A leaf's stored half-edge DLL contains precisely its odd half-edge. -/
theorem ConnChipStarInitIn.result_leafDLL {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroN : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0)
    {e : ℕ} (he : e < x.loop.m) :
    ValidDLL ((x.result q).nEdgeHead.getD (e+1) 0) (x.result q).hPrev (x.result q).hNext
      (2*(x.loop.m+1)) [2*(e+1)+1] := by
  rw [x.result_eq h]
  change ValidDLL ((affList x.loop.S.nEdgeHead 1 1 2 3 x.edgeLabels.length).set 0 2 |>.getD (e+1) 0)
    (affList x.loop.S.hPrev 2 4 2 2 (x.edgeLabels.length-1))
    (affList x.loop.S.hNext 2 2 2 4 (x.edgeLabels.length-1)) _ _
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_ne (by wr_omega),← List.getD_eq_getElem?_getD]
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_nEdgeHead]; wr_omega),hzeroP,hzeroN]
  have hhead : 2*e+3 = 2*(e+1)+1 := by wr_omega
  rw [hhead]
  refine ⟨⟨List.nodup_singleton _,?_,rfl,?_,?_⟩,?_,?_⟩
  · intro s hs; rw [List.mem_singleton] at hs; wr_omega
  · intro i hi; simp at hi
  · intro hne
    simp only [List.getLast_singleton]
    rw [getD_affList_miss (by intro i hi; wr_omega),getD_replicate_zero]
  · intro hne
    simp only [List.head_cons]
    rw [getD_affList_miss (by intro i hi; wr_omega),getD_replicate_zero]
  · intro i hi; simp at hi

/-- The actual stored traversal at the center recovers the even half-edges
in source-edge order. -/
theorem ConnChipStarInitIn.result_centerHalfEdges {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroN : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (x.result q).nodeHalfEdges 0 = (List.range x.loop.m).map (fun e => 2*(e+1)) := by
  have hdll := x.result_centerDLL h hS hlabels hN hTE hm hzeroP hzeroN
  have hcap : (x.result q).capTE = x.loop.S.capTE := by rw [x.result_eq h]; rfl
  exact (slotWalk_eq_of_validSLL hdll.toValidSLL (by rw [hcap]; wr_omega)).symm

/-- The actual stored traversal at a leaf recovers its singleton odd half-edge. -/
theorem ConnChipStarInitIn.result_leafHalfEdges {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroN : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0)
    {e : ℕ} (he : e < x.loop.m) :
    (x.result q).nodeHalfEdges (e+1) = [2*(e+1)+1] := by
  have hdll := x.result_leafDLL h hS hlabels hN hzeroP hzeroN he
  have hcap : (x.result q).capTE = x.loop.S.capTE := by rw [x.result_eq h]; rfl
  exact (slotWalk_eq_of_validSLL hdll.toValidSLL (by rw [hcap]; wr_omega)).symm

end MinorDecomp
