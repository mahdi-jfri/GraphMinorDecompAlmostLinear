module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData
import Mathlib.Data.List.GetD

/-!
# Compact vertex indices in the independent torso copy

The copying program returns a duplicate-free inverse vertex prefix which
lists exactly the source vertices. Incidence labels carry the copied vertex
set onto those vertices. Its injectivity therefore makes the copied vertex
set have exactly the prefix's length. Since all copied indices are below
that length, they form precisely its initial interval. This supplies the
compact-prefix condition used by the semantic initial-star specification.
-/

public section

namespace MinorDecomp

/-- The copy's vertex indices are exactly the valid inverse-prefix indices.
All hypotheses are array and incidence postconditions of torso copying. -/
theorem connChipCopy_compact_vertices {K G : HGraph ℕ ℕ} {C vs : List ℕ} {n : ℕ}
    (hKC : K.edges = Finset.range C.length) (hCG : C.toFinset = G.edges)
    (hv : (vs.take n).Nodup) (hvlen : n ≤ vs.length)
    (hn : n = G.verts.card)
    (hverts : ∀ e ∈ K.edges, ∀ v ∈ K.inc e, v < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi)) :
    K.verts = Finset.range n := by
  have hE : K.edges.image (fun i => C.getD i 0) = G.edges := by
    rw [hKC,connChipCopy_getD_image,hCG]
  have hinc' : ∀ e ∈ K.edges, (K.inc e).image (fun j => vs.getD j 0) = G.inc (C.getD e 0) := by
    intro e he
    have he' : e < C.length := by rw [hKC,Finset.mem_range] at he; exact he
    rw [List.getD_eq_getElem _ _ he']
    exact hinc e he'
  have hvi := connChipCopy_vertex_injOn hv hvlen hverts
  have hmap : G.verts = K.verts.image (fun j => vs.getD j 0) := by
    have hh := connChipCopy_edgeVerts_image hinc' (A := K.edges) (Finset.Subset.refl _)
    rw [hE] at hh
    exact hh
  have hc : K.verts.card = n := by
    rw [hmap,Finset.card_image_of_injOn hvi] at hn
    exact hn.symm
  have hsub : K.verts ⊆ Finset.range n := by
    intro v hv
    obtain ⟨e,he,hve⟩ := HGraph.mem_verts.mp hv
    exact Finset.mem_range.mpr (hverts e he v hve)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_range,hc]

/-- The used inverse prefix has exactly one entry for each copied vertex. -/
theorem connChipCopy_prefix_length {K : HGraph ℕ ℕ} {vs : List ℕ} {n : ℕ}
    (hvlen : n ≤ vs.length) (hcompact : K.verts = Finset.range n) :
    (vs.take n).length = K.verts.card := by
  rw [List.length_take,Nat.min_eq_left hvlen,hcompact,Finset.card_range]

/-- Restricting an inverse vertex array to its used prefix keeps its values
at every copied vertex. -/
theorem connChipCopy_prefix_getD {K : HGraph ℕ ℕ} {vs : List ℕ} {n : ℕ}
    (hvlen : n ≤ vs.length) (hcompact : K.verts = Finset.range n)
    {v : ℕ} (hv : v ∈ K.verts) : (vs.take n).getD v 0 = vs.getD v 0 := by
  have hvn : v < n := by rw [hcompact,Finset.mem_range] at hv; exact hv
  rw [List.getD_eq_getElem _ _ (by rw [List.length_take,Nat.min_eq_left hvlen]; exact hvn),
    List.getElem_take,List.getElem_eq_getD 0]

end MinorDecomp
