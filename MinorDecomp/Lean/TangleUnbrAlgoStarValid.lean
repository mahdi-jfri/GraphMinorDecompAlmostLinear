module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInitDefs
public import MinorDecomp.Lean.TangleUnbrAlgoStarInvariant
import MinorDecomp.Lean.LocalSearchSplitMath
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Lean.TDToSBDStar
import MinorDecomp.Lean.TDToSBDStarFin
import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import MinorDecomp.Wram.FastArithHook

/-!
# Validity and semantic data of the star SBD built by `connChipStar`
-/

public section

namespace MinorDecomp
/-! ## StarResult -/

/-- Expand the completed star into its labelled tree arrays, updated arena
and adhesion arrays, and final header. -/
theorem ConnChipStarInitIn.result_eq {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) :
    x.result q =
      { connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels with
        hg := q.S.hg
        teAdhHead := q.S.teAdhHead
        teAdhLen := q.S.teAdhLen
        aVert := q.S.aVert
        aNext := q.S.aNext
        nodeNext := x.loop.m+1
        teNext := x.loop.m+1
        adhNext := q.S.adhNext
        vNext := x.vertexLabels.length
        root := 0
        nSize := x.loop.S.nSize.set 0 (x.loop.m+q.S.adhNext-1) } := by
  unfold ConnChipStarInitIn.result
  rw [connChipStarLoopStored_eq h]
  rfl

/-- The original edge label of each leaf survives the arena loop and header
writes. -/
theorem ConnChipStarInitIn.result_leafLabel {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hN : x.edgeLabels.length+1 ≤ x.loop.S.capN) {i : ℕ} (hi : i < x.edgeLabels.length) :
    (x.result q).nLeafEdge.getD (i+1) 0 = x.edgeLabels.getD i 0 := by
  rw [x.result_eq h]
  exact connChipStarArrays_leafLabel hS hN hi

/-- The original vertex map survives the complete initial-star construction. -/
theorem ConnChipStarInitIn.result_vertexLabel {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) {i : ℕ} (hi : i < x.vertexLabels.length) :
    (x.result q).vGlob.getD i 0 = x.vertexLabels.getD i 0 := by
  rw [x.result_eq h]
  exact connChipStarArrays_vertexLabel x.loop.S x.edgeLabels x.vertexLabels hi

/-- The arena-loop invariant holds for the completed physical store once
its final structural validity and completion index have been established. -/
theorem ConnChipStarInitIn.result_arenaInv {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) :
    ConnChipStarArenaInv x.loop.src.toHGraph (x.result q) x.loop.m x.loop.S.hg.incNext := by
  have hI := h.2.1
  rw [hqi] at hI
  exact { hI with structural := hfinal }

/-- The center's stored size is its edge count plus the total singleton
boundary incidence count, as required by the stored torso representation. -/
theorem ConnChipStarInitIn.result_centerSize {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hS : x.loop.S.StructValid) (hN : x.loop.m+1 ≤ x.loop.S.capN) :
    (x.result q).nSize.getD 0 0 =
      x.loop.m + connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
  have hc : q.S.adhNext = 1 + connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
    simpa only [ConnChipStarInitIn.prepared,hqi] using h.2.1.cursor
  rw [x.result_eq h]
  change (x.loop.S.nSize.set 0 (x.loop.m+q.S.adhNext-1)).getD 0 0 = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_self (by rw [hS.len_nSize]; wr_omega),Option.getD_some]
  wr_omega

/-! ## StarNodes -/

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

/-! ## StarEdges -/

/-- Every initial star tree edge has its active flag set. -/
theorem ConnChipStarInitIn.result_treeEdgeActive {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).teActive.getD (e+1) 0 = 1 := by
  rw [x.result_eq h]
  change (affList x.loop.S.teActive 1 1 0 1 x.edgeLabels.length).getD (e+1) 0 = 1
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_teActive]; wr_omega)]
  wr_omega

/-- The even half-edge of each initial tree edge meets the center. -/
theorem ConnChipStarInitIn.result_centerEndpoint {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q)
    (hzero : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) {e : ℕ} :
    (x.result q).hNode.getD (2*(e+1)) 0 = 0 := by
  rw [x.result_eq h]
  change (affList x.loop.S.hNode 2 3 1 1 x.edgeLabels.length).getD (2*(e+1)) 0 = 0
  rw [getD_affList_miss (by intro i hi; wr_omega),hzero]
  exact getD_replicate_zero _ _

/-- The odd half-edge of an initial tree edge meets its leaf. -/
theorem ConnChipStarInitIn.result_leafEndpoint {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).hNode.getD (2*(e+1)+1) 0 = e+1 := by
  rw [x.result_eq h]
  change (affList x.loop.S.hNode 2 3 1 1 x.edgeLabels.length).getD (2*(e+1)+1) 0 = e+1
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_hNode]; wr_omega)]
  wr_omega

/-- Active tree-edge identifiers of the completed star are exactly `1..m`. -/
theorem ConnChipStarInitIn.result_isActiveTE_iff {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {te : ℕ} : (x.result q).isActiveTE te ↔ 1 ≤ te ∧ te ≤ x.loop.m := by
  constructor
  · rintro ⟨hpos,hlt,_⟩
    change te < x.loop.m+1 at hlt
    exact ⟨hpos,by wr_omega⟩
  · rintro ⟨hpos,hle⟩
    refine ⟨hpos,by change te < x.loop.m+1; wr_omega,?_⟩
    have hflag := x.result_treeEdgeActive h hS hlabels hTE (e := te-1) (by wr_omega)
    rwa [Nat.sub_add_cancel hpos] at hflag

/-- The center half-edge points to its paired leaf half-edge. -/
theorem ConnChipStarInitIn.result_centerOpp {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) :
    (x.result q).hOpp.getD (2*(e+1)) 0 = 2*(e+1)+1 := by
  rw [x.result_eq h]
  change (affList (affList x.loop.S.hOpp 2 2 2 3 x.edgeLabels.length) 2 3 2 2
    x.edgeLabels.length).getD (2*(e+1)) 0 = _
  rw [hlabels,getD_affList_miss (by intro i hi; wr_omega),
    getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by rw [hS.len_hOpp]; wr_omega)]
  wr_omega

/-- The leaf half-edge points back to its center half-edge. -/
theorem ConnChipStarInitIn.result_leafOpp {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) :
    (x.result q).hOpp.getD (2*(e+1)+1) 0 = 2*(e+1) := by
  rw [x.result_eq h]
  change (affList (affList x.loop.S.hOpp 2 2 2 3 x.edgeLabels.length) 2 3 2 2
    x.edgeLabels.length).getD (2*(e+1)+1) 0 = _
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [length_affList,hS.len_hOpp]; wr_omega)]
  wr_omega

/-- The center half-edge names its tree edge. -/
theorem ConnChipStarInitIn.result_centerEdge {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).hEdge.getD (2*(e+1)) 0 = e+1 := by
  rw [x.result_eq h]
  change (affList (affList x.loop.S.hEdge 2 2 1 1 x.edgeLabels.length) 2 3 1 1
    x.edgeLabels.length).getD (2*(e+1)) 0 = _
  rw [hlabels,getD_affList_miss (by intro i hi; wr_omega),
    getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by rw [hS.len_hEdge]; wr_omega)]
  wr_omega

/-- The leaf half-edge names the same tree edge. -/
theorem ConnChipStarInitIn.result_leafEdge {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).hEdge.getD (2*(e+1)+1) 0 = e+1 := by
  rw [x.result_eq h]
  change (affList (affList x.loop.S.hEdge 2 2 1 1 x.edgeLabels.length) 2 3 1 1
    x.edgeLabels.length).getD (2*(e+1)+1) 0 = _
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [length_affList,hS.len_hEdge]; wr_omega)]
  wr_omega

/-- The center half-edge owns the arena edge with the source edge's index. -/
theorem ConnChipStarInitIn.result_centerArenaEdge {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).hTorsoE.getD (2*(e+1)) 0 = e := by
  rw [x.result_eq h]
  change (affList x.loop.S.hTorsoE 2 2 1 0 x.edgeLabels.length).getD (2*(e+1)) 0 = e
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_hTorsoE]; wr_omega)]
  wr_omega

/-- Each initial arena edge points back to its owning center half-edge. -/
theorem ConnChipStarInitIn.result_arenaOwner {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hE : x.loop.m ≤ x.loop.S.hg.capE)
    {e : ℕ} (he : e < x.loop.m) : (x.result q).eToH.getD e 0 = 2*(e+1) := by
  rw [x.result_eq h]
  change (affList x.loop.S.eToH 1 0 2 2 x.edgeLabels.length).getD e 0 = _
  rw [hlabels,getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
    (by rw [hS.len_eToH]; wr_omega)]
  wr_omega

/-- Active half-edges are exactly the two halves of the numbered star edges. -/
theorem ConnChipStarInitIn.result_isActiveH_iff {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (a : ℕ) : (x.result q).isActiveH a ↔
      ∃ e < x.loop.m, a = 2*(e+1) ∨ a = 2*(e+1)+1 := by
  constructor
  · rintro ⟨hte,ha⟩
    obtain ⟨hpos,hle⟩ := (x.result_isActiveTE_iff h hS hlabels hTE).mp hte
    refine ⟨(x.result q).hEdge.getD a 0 - 1,by wr_omega,?_⟩
    rw [Nat.sub_add_cancel hpos]
    exact ha
  · rintro ⟨e,he,rfl | rfl⟩
    · refine ⟨?_,Or.inl ?_⟩
      · rw [x.result_centerEdge h hS hlabels hTE he]
        exact (x.result_isActiveTE_iff h hS hlabels hTE).mpr ⟨by wr_omega,by wr_omega⟩
      · rw [x.result_centerEdge h hS hlabels hTE he]
    · refine ⟨?_,Or.inr ?_⟩
      · rw [x.result_leafEdge h hS hlabels hTE he]
        exact (x.result_isActiveTE_iff h hS hlabels hTE).mpr ⟨by wr_omega,by wr_omega⟩
      · rw [x.result_leafEdge h hS hlabels hTE he]

/-! ## StarDLL -/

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

/-! ## StarTree -/

private theorem isTree_of_center {V : Type*} {T : SimpleGraph V} (c : V)
    (hadj : ∀ x y, T.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (x ≠ c ∧ y = c)) : T.IsTree := by
  have hreach : ∀ x, T.Reachable x c := by
    intro x
    by_cases hx : x = c
    · rw [hx]
    · exact ((hadj x c).mpr (Or.inr ⟨hx,rfl⟩)).reachable
  refine ⟨{ preconnected := fun x y => (hreach x).trans (hreach y).symm, nonempty := ⟨c⟩ },?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.isBridge_iff]
  have key : ∀ leaf y, leaf ≠ c → T.Adj leaf y → s(leaf,y) = s(v,w) →
      ∀ z, leaf ≠ z → ¬ (T.deleteEdges {s(v,w)}).Reachable leaf z := by
    intro leaf y hleaf hly hs z hz ⟨p⟩
    cases p with
    | nil => exact hz rfl
    | @cons _ y' _ h _ =>
      rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at h
      have hc : ∀ u, T.Adj leaf u → u = c := by
        intro u hu
        rcases (hadj leaf u).mp hu with ⟨h,_⟩ | ⟨_,h⟩
        · exact absurd h hleaf
        · exact h
      apply h.2
      rw [hc y' h.1,← hc y hly]
      exact hs
  rcases (hadj v w).mp hvw with ⟨_,hw⟩ | ⟨hv,_⟩
  · exact fun hr => key w v hw hvw.symm Sym2.eq_swap v hvw.ne.symm hr.symm
  · exact key v w hv hvw rfl w hvw.ne

/-- Two active nodes of the initialized store are adjacent exactly when
one is the center and the other is a leaf. -/
theorem ConnChipStarInitIn.result_adj_iff {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (u v : (x.result q).ActiveNode) :
    (x.result q).activeTree.Adj u v ↔
      (u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0) := by
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  have hbound : ∀ z : (x.result q).ActiveNode, z.1 ≤ x.loop.m := by
    intro z
    have ht : z.1 < x.loop.S.capN := by rw [← hcap]; exact z.2.1
    have hf := x.result_active h hlabels hzeroA ht
    have ha := z.2.2
    rw [hf] at ha
    by_contra hn
    rw [ite_eq_right hn] at ha
    exact Nat.zero_ne_one ha
  have hu := hbound u
  have hv := hbound v
  change (x.result q).activeAdj u v ↔ _
  constructor
  · rintro ⟨_,te,hte,hor⟩
    obtain ⟨htp,htm⟩ := (x.result_isActiveTE_iff h hS hlabels hTE).mp hte
    have h0 := x.result_centerEndpoint h hzeroN (e := te-1)
    have h1 := x.result_leafEndpoint h hS hlabels hTE (e := te-1) (by wr_omega)
    rw [Nat.sub_add_cancel htp] at h0 h1
    rcases hor with ⟨heu,hev⟩ | ⟨hev,heu⟩
    · exact Or.inl ⟨by wr_omega,by wr_omega⟩
    · exact Or.inr ⟨by wr_omega,by wr_omega⟩
  · intro hor
    refine ⟨fun heq => by rw [heq] at hor; wr_omega,?_⟩
    rcases hor with ⟨hu0,hv0⟩ | ⟨hu0,hv0⟩
    · refine ⟨v.1,(x.result_isActiveTE_iff h hS hlabels hTE).mpr ⟨by wr_omega,hv⟩,
        Or.inl ⟨?_,?_⟩⟩
      · have h0 := x.result_centerEndpoint h hzeroN (e := v.1-1)
        rw [Nat.sub_add_cancel (by wr_omega)] at h0
        rw [h0,hu0]
      · have h1 := x.result_leafEndpoint h hS hlabels hTE (e := v.1-1) (by wr_omega)
        rwa [Nat.sub_add_cancel (by wr_omega)] at h1
    · refine ⟨u.1,(x.result_isActiveTE_iff h hS hlabels hTE).mpr ⟨by wr_omega,hu⟩,
        Or.inr ⟨?_,?_⟩⟩
      · have h0 := x.result_centerEndpoint h hzeroN (e := u.1-1)
        rw [Nat.sub_add_cancel (by wr_omega)] at h0
        rw [h0,hv0]
      · have h1 := x.result_leafEndpoint h hS hlabels hTE (e := u.1-1) (by wr_omega)
        rwa [Nat.sub_add_cancel (by wr_omega)] at h1

/-- The completed initial star's active graph is a tree. -/
theorem ConnChipStarInitIn.result_isTree {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) :
    (x.result q).activeTree.IsTree := by
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  let c : (x.result q).ActiveNode := ⟨0,by rw [hcap]; wr_omega,by
    rw [x.result_active h hlabels hzeroA (by wr_omega)]
    exact ite_eq_left (Nat.zero_le _)⟩
  apply isTree_of_center c
  intro u v
  simpa only [ne_eq,Subtype.ext_iff,c] using x.result_adj_iff h hS hlabels hTE hzeroA hzeroN u v

/-! ## StarParents -/

/-- The active center node of the initialized star. -/
@[expose] def ConnChipStarInitIn.center (x : ConnChipStarInitIn) (q : ConnChipStarLoopState)
    (h : ConnChipStarLoopInv x.prepared q) (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0) : (x.result q).ActiveNode := by
  refine ⟨0,?_,?_⟩
  · rw [x.result_eq h]
    change 0 < x.loop.S.capN
    wr_omega
  · rw [x.result_active h hlabels hzeroA (by wr_omega)]
    exact ite_eq_left (Nat.zero_le _)

/-- Every noncenter node has a parent edge to the root, and that edge's
root-side branch contains the center. -/
theorem ConnChipStarInitIn.result_parent_facts {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (z : (x.result q).ActiveNode) (hz : z.1 ≠ 0) :
    let R := x.result q
    let c := x.center q h hlabels hN hzeroA
    let te := R.nParEdge.getD z.1 0
    R.isActiveTE te ∧ R.activeTree.Adj z c ∧
    ((R.hNode.getD (2*te) 0 = z.1 ∧ R.hNode.getD (2*te+1) 0 = c.1) ∨
      (R.hNode.getD (2*te) 0 = c.1 ∧ R.hNode.getD (2*te+1) 0 = z.1)) ∧
    c ∈ treeBranch R.activeTree z c := by
  dsimp only
  have hb := x.result_active_le h hlabels hzeroA z
  obtain ⟨e,he,hze⟩ : ∃ e < x.loop.m, z.1 = e+1 := ⟨z.1-1,by wr_omega,by wr_omega⟩
  have hpar : (x.result q).nParEdge.getD z.1 0 = e+1 := by
    rw [hze]
    exact x.result_leafParent h hS hlabels hN he
  rw [hpar]
  have hc : (x.center q h hlabels hN hzeroA).1 = 0 := rfl
  have hadj : (x.result q).activeTree.Adj z (x.center q h hlabels hN hzeroA) :=
    (x.result_adj_iff h hS hlabels hTE hzeroA hzeroN _ _).mpr (Or.inr ⟨hz,hc⟩)
  refine ⟨(x.result_isActiveTE_iff h hS hlabels hTE).mpr ⟨by wr_omega,by wr_omega⟩,hadj,
    Or.inr ⟨?_,?_⟩,adj_mem_treeBranch (x.result_isTree h hS hlabels hN hTE hzeroA hzeroN) hadj⟩
  · rw [x.result_centerEndpoint h hzeroN,hc]
  · rw [x.result_leafEndpoint h hS hlabels hTE he,hze]

/-! ## StarDegrees -/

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

/-! ## StarLeaves -/

/-- Every leaf of the initialized star has a source-edge index. -/
theorem ConnChipStarInitIn.result_leaf_index {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) (hz : (x.result q).activeTree.degree z ≤ 1) :
    ∃ e < x.loop.m, z.1 = e+1 := by
  have hn := (x.result_degree_le_one_iff h hS hlabels hN hTE hzeroA hzeroN hm z).mp hz
  have hb := x.result_active_le h hlabels hzeroA z
  exact ⟨z.1-1,by wr_omega,by wr_omega⟩

/-- Every initialized leaf is labelled by an edge of the original hypergraph. -/
theorem ConnChipStarInitIn.result_leaf_mem {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) (hz : (x.result q).activeTree.degree z ≤ 1) :
    (x.result q).nLeafEdge.getD z.1 0 ∈ G.edges := by
  obtain ⟨e,he,hze⟩ := x.result_leaf_index h hS hlabels hN hTE hzeroA hzeroN hm z hz
  rw [hze,x.result_leafLabel h hS (by wr_omega) (by wr_omega),← hcover]
  apply List.mem_toFinset.mpr
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem (by wr_omega)

/-- Distinct leaves retain distinct original hyperedge labels. -/
theorem ConnChipStarInitIn.result_leaf_inj {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hnd : x.edgeLabels.Nodup)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z w : (x.result q).ActiveNode) (hz : (x.result q).activeTree.degree z ≤ 1)
    (hw : (x.result q).activeTree.degree w ≤ 1)
    (heq : (x.result q).nLeafEdge.getD z.1 0 = (x.result q).nLeafEdge.getD w.1 0) : z = w := by
  obtain ⟨e,he,hze⟩ := x.result_leaf_index h hS hlabels hN hTE hzeroA hzeroN hm z hz
  obtain ⟨f,hf,hwf⟩ := x.result_leaf_index h hS hlabels hN hTE hzeroA hzeroN hm w hw
  rw [hze,hwf,x.result_leafLabel h hS (by wr_omega) (by wr_omega),
    x.result_leafLabel h hS (by wr_omega) (by wr_omega)] at heq
  have hef := getD_inj_of_nodup hnd (by wr_omega) (by wr_omega) heq
  exact Subtype.ext (by wr_omega)

/-- Every original hyperedge labels one of the initialized leaves. -/
theorem ConnChipStarInitIn.result_leaf_surj {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    {e : ℕ} (he : e ∈ G.edges) :
    ∃ z : (x.result q).ActiveNode,
      (x.result q).activeTree.degree z ≤ 1 ∧ (x.result q).nLeafEdge.getD z.1 0 = e := by
  rw [← hcover,List.mem_toFinset] at he
  obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp he
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  let z : (x.result q).ActiveNode := ⟨i+1,by rw [hcap]; wr_omega,by
    rw [x.result_active h hlabels hzeroA (by wr_omega)]
    exact ite_eq_left (by wr_omega)⟩
  refine ⟨z,x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN z (by change i+1 ≠ 0; wr_omega),?_⟩
  change (x.result q).nLeafEdge.getD (i+1) 0 = e
  rw [x.result_leafLabel h hS (by wr_omega) hi,List.getD_eq_getElem _ _ hi]
  exact hie

/-! ## StarNodeDLL -/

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

/-! ## StarArenaMath -/

/-- The center's torso slice is exactly the complete initial arena edge set. -/
theorem ConnChipStarInitIn.result_centerTorsoEdgeSet {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (x.result q).torsoEdgeSet 0 = Finset.range x.loop.m := by
  ext e
  rw [SBDState.torsoEdgeSet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    rw [x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx,List.mem_map] at ha
    obtain ⟨i,hi,rfl⟩ := ha
    have hi' := List.mem_range.mp hi
    rw [x.result_centerArenaEdge h hS hlabels hTE hi'] at he
    exact Finset.mem_range.mpr (he ▸ hi')
  · intro he
    have he' := Finset.mem_range.mp he
    refine ⟨2*(e+1),?_,x.result_centerArenaEdge h hS hlabels hTE he'⟩
    rw [x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx]
    exact List.mem_map.mpr ⟨e,List.mem_range.mpr he',rfl⟩

/-- The sum of the center's stored adhesion lengths is the accumulated
singleton-boundary incidence count. -/
theorem ConnChipStarInitIn.result_centerAdhesionSum {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (((x.result q).nodeHalfEdges 0).map fun a =>
      (x.result q).teAdhLen.getD ((x.result q).hEdge.getD a 0) 0).sum =
        connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
  have hI := x.result_arenaInv h hqi hfinal
  rw [x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx,List.map_map]
  have heq : (List.range x.loop.m).map (fun e =>
      (x.result q).teAdhLen.getD ((x.result q).hEdge.getD (2*(e+1)) 0) 0) =
      (List.range x.loop.m).map (fun e => x.loop.src.toHGraph.lam {e}) := by
    apply List.map_congr_left
    intro e he
    have he' := List.mem_range.mp he
    rw [x.result_centerEdge h hS hlabels hTE he',hI.adhesionLen e he']
  change ((List.range x.loop.m).map (fun e =>
    (x.result q).teAdhLen.getD ((x.result q).hEdge.getD (2*(e+1)) 0) 0)).sum = _
  rw [heq]
  unfold connChipStarAdhSum
  simpa only [List.toFinset_range] using (List.sum_toFinset _ (List.nodup_range (n := x.loop.m))).symm

/-- The initial center's stored size meets the node-size equation of the
stored superbranch decomposition. -/
theorem ConnChipStarInitIn.result_node_size_center {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (x.result q).nSize.getD 0 0 = (x.result q).nDeg.getD 0 0 +
      (((x.result q).nodeHalfEdges 0).map fun a =>
        (x.result q).teAdhLen.getD ((x.result q).hEdge.getD a 0) 0).sum := by
  rw [x.result_centerSize h hqi hS hN,x.result_centerDegree h hS hlabels hN,
    x.result_centerAdhesionSum h hqi hfinal hS hlabels hN hTE hm hzeroP hzeroNx]

/-! ## StarVertices -/

/-- Every incidence in a processed arena edge is a source vertex. -/
theorem ConnChipStarArenaInv.inc_mem_sourceVerts {G : HGraph ℕ ℕ} {S : SBDState}
    {m startInc e v : ℕ} (hI : ConnChipStarArenaInv G S m startInc)
    (hE : G.edges = Finset.range m) (he : e ∈ S.hg.toHGraph.edges)
    (hv : v ∈ S.hg.toHGraph.inc e) : v ∈ G.verts := by
  rw [hI.edges,Finset.mem_range] at he
  rw [hI.inc e he] at hv
  have heG : e ∈ G.edges := by rw [hE]; exact Finset.mem_range.mpr he
  exact G.inc_subset_verts heG (G.bd_singleton_subset e hv)

/-- Source-vertex bounds give both the local and original label bounds of
every initial arena incidence. -/
theorem ConnChipStarInitIn.result_arena_verts_lt {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid)
    (hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m)
    (hbound : ∀ v ∈ x.loop.src.toHGraph.verts,
      v < x.vertexLabels.length ∧ (x.result q).vGlob.getD v 0 < (x.result q).capVG)
    {e v : ℕ} (he : e ∈ (x.result q).hg.toHGraph.edges)
    (hv : v ∈ (x.result q).hg.toHGraph.inc e) :
    v < (x.result q).vNext ∧ (x.result q).vGlob.getD v 0 < (x.result q).capVG := by
  have hI := x.result_arenaInv h hqi hfinal
  exact hbound v (hI.inc_mem_sourceVerts hsrcE he hv)

/-- Every local vertex in the initial center torso belongs to the source
vertex set, since the center owns precisely the arena's active edges. -/
theorem ConnChipStarInitIn.result_centerVertices_subset {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0)
    (hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m) :
    (x.result q).torsoVertSet 0 ⊆ x.loop.src.toHGraph.verts := by
  have hI := x.result_arenaInv h hqi hfinal
  intro v hv
  change v ∈ (x.result q).hg.toHGraph.edgeVerts ((x.result q).torsoEdgeSet 0) at hv
  obtain ⟨e,he,hve⟩ := HGraph.mem_edgeVerts.mp hv
  rw [x.result_centerTorsoEdgeSet h hS hlabels hN hTE hm hzeroP hzeroNx,← hI.edges] at he
  exact hI.inc_mem_sourceVerts hsrcE he hve

/-- An injective original-vertex map remains injective on the stored center
torso's local vertex set. -/
theorem ConnChipStarInitIn.result_centerVertexMap_inj {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0)
    (hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m)
    (hinj : Set.InjOn (fun v => (x.result q).vGlob.getD v 0) x.loop.src.toHGraph.verts) :
    Set.InjOn (fun v => (x.result q).vGlob.getD v 0) ((x.result q).torsoVertSet 0) :=
  hinj.mono (x.result_centerVertices_subset h hqi hfinal hS hlabels hN hTE hm hzeroP hzeroNx hsrcE)

/-! ## StarAdhesions -/

/-- The stored traversal represents the mapped singleton boundary, without
needing any injectivity assumption on the original vertex labels. -/
theorem ConnChipStarArenaInv.adhesion_image {G : HGraph ℕ ℕ} {S : SBDState} {i startInc e : ℕ}
    (hI : ConnChipStarArenaInv G S i startInc) (he : e < i) :
    ((S.teAdhSlots (e+1)).map (fun a => S.aVert.getD a 0)).toFinset =
      (G.bd {e}).image (fun v => S.vGlob.getD v 0) := by
  obtain ⟨slots,hs,_,hm⟩ := hI.adhesion e he
  have hslots : slots = S.teAdhSlots (e+1) :=
    slotWalk_eq_of_validSLL hs hI.structural.adhNext_le
  rwa [hslots] at hm

/-- Every processed star edge has the required stored adhesion SLL, length,
distinct original vertex labels, and exact mapped boundary. -/
theorem ConnChipStarArenaInv.adhesion_facts {G : HGraph ℕ ℕ} {S : SBDState} {i startInc e : ℕ}
    (hI : ConnChipStarArenaInv G S i startInc) (he : e < i)
    (hinj : Set.InjOn (fun v => S.vGlob.getD v 0) (G.bd {e}))
    (hbound : ∀ v ∈ G.bd {e}, S.vGlob.getD v 0 < S.capVG) :
    ValidSLL (S.teAdhHead.getD (e+1) 0) S.aNext S.adhNext (S.teAdhSlots (e+1)) ∧
    (S.teAdhSlots (e+1)).length = S.teAdhLen.getD (e+1) 0 ∧
    ((S.teAdhSlots (e+1)).map (fun a => S.aVert.getD a 0)).Nodup ∧
    (∀ a ∈ S.teAdhSlots (e+1), S.aVert.getD a 0 < S.capVG) ∧
    ((S.teAdhSlots (e+1)).map (fun a => S.aVert.getD a 0)).toFinset =
      (G.bd {e}).image (fun v => S.vGlob.getD v 0) := by
  obtain ⟨slots,hs,hsl,hm⟩ := hI.adhesion e he
  have hslots : slots = S.teAdhSlots (e+1) :=
    slotWalk_eq_of_validSLL hs hI.structural.adhNext_le
  rw [← hslots]
  refine ⟨hs,hsl.trans (hI.adhesionLen e he).symm,?_,?_,hm⟩
  · have hc : (slots.map (fun a => S.aVert.getD a 0)).toFinset.card =
        (slots.map (fun a => S.aVert.getD a 0)).length := by
      rw [hm,Finset.card_image_of_injOn hinj,List.length_map,hsl]
      rfl
    have hn : ((slots.map (fun a => S.aVert.getD a 0)) : Multiset ℕ).Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp hc
    exact Multiset.coe_nodup.mp hn
  · intro a ha
    have hmema : S.aVert.getD a 0 ∈ (slots.map (fun b => S.aVert.getD b 0)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [hm] at hmema
    obtain ⟨v,hv,hlabel⟩ := Finset.mem_image.mp hmema
    rw [← hlabel]
    exact hbound v hv

/-! ## StarValid -/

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

/-! ## StarValidAdh -/

/-- A valid initialized star has accurate adhesions when its source and
original hyperedge labels preserve singleton boundaries. -/
theorem ConnChipStarInitIn.result_validAdh {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hV : (x.result q).Valid G) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (hbd : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.bd {e}).image (fun v => (x.result q).vGlob.getD v 0) =
        G.bd {x.edgeLabels.getD e 0}) : (x.result q).ValidAdh G := by
  refine ⟨hV,fun te hte => ?_⟩
  obtain ⟨hpos,hle⟩ := (x.result_isActiveTE_iff h hS hlabels hTE).mp hte
  obtain ⟨e,rfl⟩ : ∃ e, te = e+1 := ⟨te-1,by wr_omega⟩
  have he : e < x.loop.m := by wr_omega
  dsimp only
  suffices key : ∀ u v : (x.result q).ActiveNode, u.1 = 0 → v.1 = e+1 →
      (((x.result q).teAdhSlots (e+1)).map (fun a => (x.result q).aVert.getD a 0)).toFinset =
        hV.toSBD.adh u v from
    key _ _ (x.result_centerEndpoint h hzeroN) (x.result_leafEndpoint h hS hlabels hTE he)
  intro u v hu hv
  have hadj : (x.result q).activeTree.Adj v u :=
    (x.result_adj_iff h hS hlabels hTE hzeroA hzeroN _ _).mpr (Or.inr ⟨by wr_omega,hu⟩)
  have hvdeg := x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN v (by wr_omega)
  have hsym : hV.toSBD.adh u v = hV.toSBD.adh v u := hV.toSBD.adh_symm hadj
  have hleaf : hV.toSBD.adh v u = G.bd {x.edgeLabels.getD e 0} := by
    unfold SuperbranchDecomp.adh
    rw [hV.toSBD.edgeSide_leaf hvdeg hadj]
    change G.bd {(x.result q).nLeafEdge.getD v.1 0} = _
    rw [hv,x.result_leafLabel h hS (by wr_omega) (by wr_omega)]
  have hI := x.result_arenaInv h hqi hV.toStructValid
  exact (hI.adhesion_image he).trans ((hbd e he).trans (hleaf.symm.trans hsym.symm))

/-- Accurate adhesions follow from the copy program's incidence-label data.
Singleton-boundary preservation is proved from that data, not assumed. -/
theorem ConnChipStarInitIn.result_validAdh_of_incidence_labels {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hV : (x.result q).Valid G) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hnd : x.edgeLabels.Nodup) (hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (hinj : Set.InjOn (fun v => (x.result q).vGlob.getD v 0) x.loop.src.toHGraph.verts)
    (hinc : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.inc e).image (fun v => (x.result q).vGlob.getD v 0) =
        G.inc (x.edgeLabels.getD e 0)) : (x.result q).ValidAdh G := by
  have hE : x.loop.src.toHGraph.edges.image (fun e => x.edgeLabels.getD e 0) = G.edges := by
    rw [hsrcE,← hlabels,connChipCopy_getD_image,hcover]
  have hei : Set.InjOn (fun e => x.edgeLabels.getD e 0) x.loop.src.toHGraph.edges := by
    rw [hsrcE,← hlabels]
    exact connChipCopy_getD_injOn hnd
  have hinc' : ∀ e ∈ x.loop.src.toHGraph.edges,
      (x.loop.src.toHGraph.inc e).image (fun v => (x.result q).vGlob.getD v 0) =
        G.inc (x.edgeLabels.getD e 0) := by
    intro e he
    rw [hsrcE,Finset.mem_range] at he
    exact hinc e he
  apply x.result_validAdh h hqi hV hS hlabels hN hTE hzeroA hzeroN
  intro e he
  have hs : ({e} : Finset ℕ) ⊆ x.loop.src.toHGraph.edges := by
    rw [Finset.singleton_subset_iff,hsrcE,Finset.mem_range]
    exact he
  have hb := connChipCopy_bd_image hE hei hinj hinc' hs
  simpa only [Finset.image_singleton] using hb.symm

/-! ## StarSemanticData -/

/-- Data and capacity conditions for interpreting the initialized star as
a decomposition of the original hypergraph `G`. -/
@[expose] def connChipStarSemanticData (G : HGraph ℕ ℕ) (x : ConnChipStarInitIn) : Prop :=
  x.loop.S.StructValid ∧ x.edgeLabels.length = x.loop.m ∧ x.edgeLabels.toFinset = G.edges ∧
  x.edgeLabels.Nodup ∧ x.loop.src.toHGraph.edges = Finset.range x.loop.m ∧
  x.loop.m+1 ≤ x.loop.S.capN ∧ x.loop.m+2 ≤ x.loop.S.capTE ∧
  x.loop.m ≤ x.loop.S.hg.capE ∧ 3 ≤ x.loop.m ∧
  x.loop.S.nActive = List.replicate x.loop.S.capN 0 ∧
  x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0 ∧
  x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0 ∧
  x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0 ∧
  x.loop.S.nIsLeaf.getD 0 0 = 0 ∧ x.loop.S.nParEdge.getD 0 0 = 0 ∧
  Set.InjOn (fun v => x.vertexLabels.getD v 0) x.loop.src.toHGraph.verts ∧
  (∀ v ∈ x.loop.src.toHGraph.verts,
    v < x.vertexLabels.length ∧ x.vertexLabels.getD v 0 < x.loop.S.capVG) ∧
  (∀ e < x.loop.m,
    (x.loop.src.toHGraph.inc e).image (fun v => x.vertexLabels.getD v 0) =
      G.inc (x.edgeLabels.getD e 0)) ∧
  x.vertexLabels.length = x.loop.src.toHGraph.verts.card

/-- The actual copied incidence arrays suffice for full stored validity and
adhesion accuracy of the verified initializer's output. -/
theorem ConnChipStarInitIn.result_validAdh_of_data {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (hd : connChipStarSemanticData G x)
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) : (x.result q).ValidAdh G := by
  rcases hd with ⟨hS,hlabels,hcover,hnd,hsrcE,hN,hTE,hE,hm,hzeroA,hzeroHN,
    hzeroP,hzeroNx,hzeroIL,hzeroPar,hinj,hbound,hinc,_hcompact⟩
  have hmap : ∀ v ∈ x.loop.src.toHGraph.verts,
      (x.result q).vGlob.getD v 0 = x.vertexLabels.getD v 0 :=
    fun v hv => x.result_vertexLabel h (hbound v hv).1
  have hcapVG : (x.result q).capVG = x.loop.S.capVG := by rw [x.result_eq h]; rfl
  have hinj' : Set.InjOn (fun v => (x.result q).vGlob.getD v 0) x.loop.src.toHGraph.verts := by
    intro v hv w hw heq
    apply hinj hv hw
    change (x.result q).vGlob.getD v 0 = (x.result q).vGlob.getD w 0 at heq
    change x.vertexLabels.getD v 0 = x.vertexLabels.getD w 0
    rwa [hmap v hv,hmap w hw] at heq
  have hbound' : ∀ v ∈ x.loop.src.toHGraph.verts,
      v < x.vertexLabels.length ∧ (x.result q).vGlob.getD v 0 < (x.result q).capVG := by
    intro v hv
    rw [hmap v hv,hcapVG]
    exact hbound v hv
  have hinc' : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.inc e).image (fun v => (x.result q).vGlob.getD v 0) =
        G.inc (x.edgeLabels.getD e 0) := by
    intro e he
    rw [← hinc e he]
    apply Finset.image_congr
    intro v hv
    have heG : e ∈ x.loop.src.toHGraph.edges := by rw [hsrcE]; exact Finset.mem_range.mpr he
    exact hmap v (x.loop.src.toHGraph.inc_subset_verts heG hv)
  have hV := x.result_valid h hqi hfinal hS hlabels hcover hnd hsrcE hN hTE hE hm
    hzeroA hzeroHN hzeroP hzeroNx hzeroIL hzeroPar hinj' hbound'
  exact x.result_validAdh_of_incidence_labels h hqi hV hS hlabels hcover hnd hsrcE hN hTE
    hzeroA hzeroHN hinj' hinc'

end MinorDecomp
