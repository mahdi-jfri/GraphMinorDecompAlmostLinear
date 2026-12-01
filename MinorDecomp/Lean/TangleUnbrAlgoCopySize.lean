module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData
public import MinorDecomp.Lean.HGraphDelBd
import Mathlib.Data.List.GetD

/-!
# Exact size preservation by independent torso copying

Injective edge and vertex labels preserve the edge count and every incidence
cardinality. Thus the independent copy has exactly the source torso's size,
not a rank times edge-count estimate. The existing incidence work function
also equals the hypergraph size plus one when its edge list enumerates all
edges. These identities charge copying and star initialization to one size.
-/

public section

namespace MinorDecomp

/-- Incidence-preserving injective labels preserve the hypergraph's size. -/
theorem connChipCopy_size {K G : HGraph ℕ ℕ} {em vm : ℕ → ℕ}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e)) : K.size = G.size := by
  symm
  unfold HGraph.size
  rw [← hE,Finset.card_image_of_injOn hei,Finset.sum_image hei]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [← hinc e he,Finset.card_image_of_injOn (hvi.mono (K.inc_subset_verts he))]

/-- The actual copied edge and inverse-vertex arrays prove exact size
preservation without adding a size claim to the copying contract. -/
theorem connChipCopy_size_of_arrays {K G : HGraph ℕ ℕ} {C vs : List ℕ} {n : ℕ}
    (hKC : K.edges = Finset.range C.length) (hCG : C.toFinset = G.edges) (hC : C.Nodup)
    (hv : (vs.take n).Nodup) (hvlen : n ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ v ∈ K.inc e, v < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi)) : K.size = G.size := by
  have hE : K.edges.image (fun i => C.getD i 0) = G.edges := by
    rw [hKC,connChipCopy_getD_image,hCG]
  have hei : Set.InjOn (fun i => C.getD i 0) K.edges := by
    rw [hKC]
    exact connChipCopy_getD_injOn hC
  apply connChipCopy_size hE hei (connChipCopy_vertex_injOn hv hvlen hverts)
  intro e he
  have he' : e < C.length := by rw [hKC,Finset.mem_range] at he; exact he
  rw [List.getD_eq_getElem _ _ he']
  exact hinc e he'

end MinorDecomp
