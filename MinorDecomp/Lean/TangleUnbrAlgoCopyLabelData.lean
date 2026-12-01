module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyLabels
import Mathlib.Data.List.GetD

/-!
# Label bijections supplied by the local copy arrays

The edge list of the copy is duplicate-free, and the used prefix of its
inverse vertex array is duplicate-free. Their array indices therefore give
injective labels. This file supplies the hypotheses of the boundary and
unbreakability transfer lemmas from exactly those array facts.
-/

public section

namespace MinorDecomp

/-- Indices of a duplicate-free array label distinct entries. -/
theorem connChipCopy_getD_injOn {xs : List ℕ} (hxs : xs.Nodup) :
    Set.InjOn (fun i => xs.getD i 0) (Finset.range xs.length) := by
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hinj := List.nodup_iff_injective_getElem.mp hxs
  have hEq := hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) (by
    simpa only [List.getElem_eq_getD 0] using hij)
  exact congrArg Fin.val hEq

/-- The labels of all valid array indices are exactly the array's entries. -/
theorem connChipCopy_getD_image (xs : List ℕ) :
    (Finset.range xs.length).image (fun i => xs.getD i 0) = xs.toFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    rw [List.mem_toFinset, List.getD_eq_getElem xs 0 hi']
    exact List.getElem_mem hi'
  · intro hx
    obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by
      rw [List.getD_eq_getElem xs 0 hi]; exact hEq⟩

/-- The used inverse vertex prefix labels the copied incident vertices
injectively. No claim is made about unused array entries. -/
theorem connChipCopy_vertex_injOn {K : HGraph ℕ ℕ} {vs : List ℕ} {vLen : ℕ}
    (hnd : (vs.take vLen).Nodup) (hlen : vLen ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ j ∈ K.inc e, j < vLen) :
    Set.InjOn (fun j => vs.getD j 0) K.verts := by
  have hbound {j : ℕ} (hj : j ∈ K.verts) : j < vLen := by
    obtain ⟨e, he, hj⟩ := HGraph.mem_verts.mp hj
    exact hverts e he j hj
  intro i hi j hj hij
  have hi' : i < (vs.take vLen).length := by rw [List.length_take]; have := hbound hi; omega
  have hj' : j < (vs.take vLen).length := by rw [List.length_take]; have := hbound hj; omega
  apply connChipCopy_getD_injOn hnd (Finset.mem_range.mpr hi') (Finset.mem_range.mpr hj')
  change (vs.take vLen).getD i 0 = (vs.take vLen).getD j 0
  rw [List.getD_eq_getElem (vs.take vLen) 0 hi', List.getD_eq_getElem (vs.take vLen) 0 hj', List.getElem_take, List.getElem_take,
    List.getElem_eq_getD 0, List.getElem_eq_getD 0]
  exact hij

/-- The array postconditions of the local-copy program suffice to transfer
unbreakability from the labelled torso to the independently stored graph. -/
theorem connChipCopy_unbreakable_of_arrays {K G : HGraph ℕ ℕ} {C vs : List ℕ} {vLen s k : ℕ}
    (hKC : K.edges = Finset.range C.length) (hCG : C.toFinset = G.edges) (hC : C.Nodup)
    (hv : (vs.take vLen).Nodup) (hvlen : vLen ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ j ∈ K.inc e, j < vLen)
    (hinc : ∀ i (hi : i < C.length), (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi))
    (hun : G.IsUnbreakable s k) : K.IsUnbreakable s k := by
  have hE : K.edges.image (fun i => C.getD i 0) = G.edges := by
    rw [hKC, connChipCopy_getD_image, hCG]
  have hei : Set.InjOn (fun i => C.getD i 0) K.edges := by
    rw [hKC]
    exact connChipCopy_getD_injOn hC
  have hvi := connChipCopy_vertex_injOn hv hvlen hverts
  apply connChipCopy_isUnbreakable hE hei hvi
  · intro e he
    have he' : e < C.length := Finset.mem_range.mp (hKC ▸ he)
    rw [List.getD_eq_getElem C 0 he']
    exact hinc e he'
  · exact hun

end MinorDecomp
