module

public import MinorDecomp.Lean.TangleUnbrAlgoContractMath
public import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData
import Mathlib.Data.List.GetD

/-!
# Structural bounds of the independently copied child torso

In Lemma 11.4 a split keeps the chip side as a new torso, with one boundary
edge for the other side. The complement-copy program supplies its actual
edge indices and inverse vertex labels. These labels identify the copy
with contraction of the complement, so Claim 1 preserves unbreakability and
rank for the child's local search store as well as the remaining store.
-/

public section

namespace MinorDecomp

open HGraph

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

end MinorDecomp
