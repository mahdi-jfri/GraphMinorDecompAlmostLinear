module

public import MinorDecomp.Lean.TangleUnbrAlgoStarNodes
public import MinorDecomp.Lean.TangleUnbrAlgoStarEdges
import MinorDecomp.Lean.TDToSBDStar

/-!
# The completed initial star is a tree

The active nodes and half-edge endpoints written by the initializer give
exactly the edges between the center and each leaf. Thus the active graph
is connected. Each edge isolates its leaf when deleted, so every edge is a
bridge and the graph is acyclic. This supplies the tree condition for the
initial superbranch decomposition of Lemma 11.4.
-/

public section

namespace MinorDecomp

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

end MinorDecomp
