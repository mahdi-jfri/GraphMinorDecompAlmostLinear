module

public import MinorDecomp.Lean.TangleUnbrAlgoStarResult
import MinorDecomp.Lean.TDToSBDStarFin

/-!
# Tree edges of the stored initial star

The completed initializer numbers the leaf tree edges from one to `m`.
Their even half-edges meet the center and their odd half-edges meet the
corresponding leaves. The array equations below follow directly from the
existing affine-array builder, with zeroed source endpoint arrays.
-/

public section

namespace MinorDecomp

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

end MinorDecomp
