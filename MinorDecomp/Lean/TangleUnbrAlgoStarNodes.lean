module

public import MinorDecomp.Lean.TangleUnbrAlgoStarResult
import MinorDecomp.Lean.TDToSBDStarFin

/-!
# Nodes of the stored initial star

The initialization in Lemma 11.4 starts from fresh zeroed tree arrays.
The labelled star-array builder activates the center and one leaf per source
edge. Its degree and parent arrays describe that star. This file derives
those values for the completed physical store from the initializer's exact
array postcondition, reusing the affine-array lookup lemmas.
-/

public section

namespace MinorDecomp

/-- Precisely the center and the first `m` leaves are active after fresh
initialization. -/
theorem ConnChipStarInitIn.result_active {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hzero : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    {t : ℕ} (ht : t < x.loop.S.capN) :
    (x.result q).nActive.getD t 0 = if t ≤ x.loop.m then 1 else 0 := by
  rw [x.result_eq h]
  change (affList x.loop.S.nActive 1 0 0 1 (x.edgeLabels.length+1)).getD t 0 = _
  rw [hzero,hlabels]
  by_cases htm : t ≤ x.loop.m
  · rw [ite_eq_left htm,getD_affList_hit (i := t) (by wr_omega) (by wr_omega) (by wr_omega) (by simpa)]
    wr_omega
  · rw [ite_eq_right htm,getD_affList_miss (by intro i hi; wr_omega)]
    exact getD_replicate_zero _ _

/-- Every active node's number is at most the number of source hyperedges. -/
theorem ConnChipStarInitIn.result_active_le {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hlabels : x.edgeLabels.length = x.loop.m)
    (hzero : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (z : (x.result q).ActiveNode) : z.1 ≤ x.loop.m := by
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  have ht : z.1 < x.loop.S.capN := by rw [← hcap]; exact z.2.1
  have hf := x.result_active h hlabels hzero ht
  have ha := z.2.2
  rw [hf] at ha
  by_contra hn
  rw [ite_eq_right hn] at ha
  exact Nat.zero_ne_one ha

/-- The center keeps its non-leaf flag from the fresh store. -/
theorem ConnChipStarInitIn.result_centerFlag {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hzero : x.loop.S.nIsLeaf.getD 0 0 = 0) :
    (x.result q).nIsLeaf.getD 0 0 = 0 := by
  rw [x.result_eq h]
  change (affList x.loop.S.nIsLeaf 1 1 0 1 x.edgeLabels.length).getD 0 0 = 0
  rw [getD_affList_miss (by intro i hi; wr_omega)]
  exact hzero

/-- Every source edge has a leaf flag at its node. -/
theorem ConnChipStarInitIn.result_leafFlag {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hN : x.loop.m+1 ≤ x.loop.S.capN)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).nIsLeaf.getD (e+1) 0 = 1 := by
  rw [x.result_eq h]
  change (affList x.loop.S.nIsLeaf 1 1 0 1 x.edgeLabels.length).getD (e+1) 0 = 1
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_nIsLeaf]; wr_omega)]
  wr_omega

/-- The center's stored degree is the number of source hyperedges. -/
theorem ConnChipStarInitIn.result_centerDegree {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hN : x.loop.m+1 ≤ x.loop.S.capN) :
    (x.result q).nDeg.getD 0 0 = x.loop.m := by
  rw [x.result_eq h]
  change ((affList x.loop.S.nDeg 1 1 0 1 x.edgeLabels.length).set 0 x.edgeLabels.length).getD 0 0 = _
  rw [getD_set_eq (by rw [length_affList,hS.len_nDeg]; wr_omega),hlabels]

/-- Each leaf has stored degree one. -/
theorem ConnChipStarInitIn.result_leafDegree {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hN : x.loop.m+1 ≤ x.loop.S.capN)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).nDeg.getD (e+1) 0 = 1 := by
  rw [x.result_eq h]
  change ((affList x.loop.S.nDeg 1 1 0 1 x.edgeLabels.length).set 0 x.edgeLabels.length).getD (e+1) 0 = 1
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_ne (by wr_omega),← List.getD_eq_getElem?_getD]
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_nDeg]; wr_omega)]
  wr_omega

/-- The center keeps its null parent pointer from the fresh store. -/
theorem ConnChipStarInitIn.result_centerParent {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hzero : x.loop.S.nParEdge.getD 0 0 = 0) :
    (x.result q).nParEdge.getD 0 0 = 0 := by
  rw [x.result_eq h]
  change (affList x.loop.S.nParEdge 1 1 1 1 x.edgeLabels.length).getD 0 0 = 0
  rw [getD_affList_miss (by intro i hi; wr_omega)]
  exact hzero

/-- The parent edge of a leaf joins it to the center. -/
theorem ConnChipStarInitIn.result_leafParent {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hN : x.loop.m+1 ≤ x.loop.S.capN)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).nParEdge.getD (e+1) 0 = e+1 := by
  rw [x.result_eq h]
  change (affList x.loop.S.nParEdge 1 1 1 1 x.edgeLabels.length).getD (e+1) 0 = e+1
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_nParEdge]; wr_omega)]
  wr_omega

end MinorDecomp
