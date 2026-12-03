module

public import MinorDecomp.Lean.TangleUnbrAlgoStarSemanticData
public import MinorDecomp.Lean.TangleUnbrAlgoCopyCompact
import MinorDecomp.Lean.LocalChipPick
import MinorDecomp.Lean.TDToSBDStarFin
import Mathlib.Data.List.GetD

/-!
# Supplying the star's semantic data from torso copying

The independent copy's edge and inverse vertex arrays already give the
label correspondence needed by the initial-star builder. Its vertex prefix
is compact, as proved from the incidence postconditions. A fresh destination
store supplies the zero tree arrays. This file assembles these facts into
the semantic entry's input condition, without assuming a decomposition or a
boundary-preservation result.
-/

public section

namespace MinorDecomp

/-- The actual torso-copy arrays and a fresh destination store satisfy the
semantic input condition of the initial-star builder. -/
theorem connChipStarSemanticData_of_copy {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {vs : List ℕ} {n : ℕ} (hS : x.loop.S.StructValid)
    (hFresh : x.loop.S = emptySBDState x.loop.S.capN x.loop.S.capTE x.loop.S.capA
      x.loop.S.hg.capV x.loop.S.hg.capE x.loop.S.hg.capI x.loop.S.capVG)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hnd : x.edgeLabels.Nodup)
    (hKC : x.loop.src.toHGraph.edges = Finset.range x.edgeLabels.length)
    (hv : (vs.take n).Nodup) (hvlen : n ≤ vs.length)
    (hvset : (vs.take n).toFinset = G.verts) (hn : n = G.verts.card)
    (hverts : ∀ e ∈ x.loop.src.toHGraph.edges, ∀ v ∈ x.loop.src.toHGraph.inc e, v < n)
    (hinc : ∀ i (hi : i < x.edgeLabels.length),
      (x.loop.src.toHGraph.inc i).image (fun j => vs.getD j 0) = G.inc (x.edgeLabels[i]'hi))
    (hvertexLabels : x.vertexLabels = vs.take n)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hE : x.loop.m ≤ x.loop.S.hg.capE) (hm : 3 ≤ x.loop.m)
    (hGbound : ∀ v ∈ G.verts, v < x.loop.S.capVG) : connChipStarSemanticData G x := by
  have hcompact := connChipCopy_compact_vertices hKC hcover hv hvlen hn hverts hinc
  have hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m := by rw [hKC,hlabels]
  have hvinj : Set.InjOn (fun v => x.vertexLabels.getD v 0) x.loop.src.toHGraph.verts := by
    rw [hvertexLabels,hcompact]
    have hi := connChipCopy_getD_injOn hv
    simpa only [List.length_take,Nat.min_eq_left hvlen] using hi
  have hbound : ∀ v ∈ x.loop.src.toHGraph.verts,
      v < x.vertexLabels.length ∧ x.vertexLabels.getD v 0 < x.loop.S.capVG := by
    intro v hvK
    have hvn : v < n := by rw [hcompact,Finset.mem_range] at hvK; exact hvK
    have hmV : vs.getD v 0 ∈ G.verts :=
      hvset ▸ List.mem_toFinset.mpr (getD_mem_take hvn hvlen)
    rw [hvertexLabels,connChipCopy_prefix_getD hvlen hcompact hvK,
      List.length_take,Nat.min_eq_left hvlen]
    exact ⟨hvn,hGbound _ hmV⟩
  have hinc' : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.inc e).image (fun v => x.vertexLabels.getD v 0) =
        G.inc (x.edgeLabels.getD e 0) := by
    intro e he
    have he' : e < x.edgeLabels.length := by wr_omega
    have heK : e ∈ x.loop.src.toHGraph.edges := by rw [hKC,Finset.mem_range]; exact he'
    rw [hvertexLabels,List.getD_eq_getElem x.edgeLabels 0 he',← hinc e he']
    apply Finset.image_congr
    intro v hvK
    exact connChipCopy_prefix_getD hvlen hcompact (x.loop.src.toHGraph.inc_subset_verts heK hvK)
  have hlength : x.vertexLabels.length = x.loop.src.toHGraph.verts.card := by
    rw [hvertexLabels]
    exact connChipCopy_prefix_length hvlen hcompact
  refine ⟨hS,hlabels,hcover,hnd,hsrcE,hN,hTE,hE,hm,?_,?_,?_,?_,?_,?_,hvinj,hbound,hinc',hlength⟩
  all_goals rw [hFresh]; first | rfl | exact getD_replicate_zero _ _

end MinorDecomp
