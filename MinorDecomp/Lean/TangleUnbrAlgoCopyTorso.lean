module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData
public import MinorDecomp.Lean.SBDReplaceHelpers
import MinorDecomp.Lean.TangleUnbrAlgoCopyCompact
import MinorDecomp.Lean.TangleUnbrAlgoCopySize

/-!
# Unbreakability and rank of the independently copied torso

The global arena contains several disjoint torso graphs. The local test of
Lemma 11.4 uses the copy of a single torso, labelled by its edge list and
inverse vertex array. This file derives that copy's unbreakability and rank
bound from the source torso and the copy program's array postconditions.
-/

public section

namespace MinorDecomp

/-- A duplicate-free inverse vertex prefix with the stated vertex set has
room for all of its indices. -/
theorem connChipCopy_vertex_length {vs : List ℕ} {n : ℕ} {V : Finset ℕ}
    (hnd : (vs.take n).Nodup) (hset : (vs.take n).toFinset = V) (hn : n = V.card) :
    n ≤ vs.length := by
  have hc := congrArg Finset.card hset
  rw [List.toFinset_card_of_nodup hnd, List.length_take, ← hn] at hc
  wr_omega

/-- The labels produced when copying one stored torso carry its
unbreakability and rank bound to the new local graph. This supplies the
local-test hypotheses in the initialization of Lemma 11.4. -/
theorem connChipCopy_torso_properties {S : SBDState} {t s k r n : ℕ}
    {K : HGraph ℕ ℕ} {C vs : List ℕ}
    (hKC : K.edges = Finset.range C.length) (hC : C.Nodup)
    (hCS : C.toFinset = S.torsoEdgeSet t)
    (hv : (vs.take n).Nodup)
    (hvset : (vs.take n).toFinset = S.hg.toHGraph.edgeVerts C.toFinset)
    (hn : n = (S.hg.toHGraph.edgeVerts C.toFinset).card)
    (hverts : ∀ e ∈ K.edges, ∀ j ∈ K.inc e, j < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = S.hg.toHGraph.inc (C[i]'hi))
    (hun : (S.torsoHGraph t).IsUnbreakable s k) (hr : (S.torsoHGraph t).rank ≤ r) :
    K.IsUnbreakable s k ∧ K.rank ≤ r := by
  have hvlen := connChipCopy_vertex_length hv hvset hn
  have hCT : C.toFinset = (S.torsoHGraph t).edges := hCS
  have hincT (i : ℕ) (hi : i < C.length) :
      (K.inc i).image (fun j => vs.getD j 0) = (S.torsoHGraph t).inc (C[i]'hi) := by
    have he : C[i] ∈ S.torsoEdgeSet t := hCS ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
    rw [SBDState.torsoHGraph_inc_of_mem he]
    exact hinc i hi
  refine ⟨connChipCopy_unbreakable_of_arrays hKC hCT hC hv hvlen hverts hincT hun, ?_⟩
  have hE : K.edges.image (fun i => C.getD i 0) = (S.torsoHGraph t).edges := by
    rw [hKC, connChipCopy_getD_image, hCT]
  have hvi := connChipCopy_vertex_injOn hv hvlen hverts
  apply (connChipCopy_rank_le hE hvi ?_).trans hr
  intro e he
  have he' : e < C.length := Finset.mem_range.mp (hKC ▸ he)
  simpa only [List.getElem_eq_getD 0] using hincT e he'

/-- The actual stored-torso copy has compact vertex indices and exactly
the source torso's hypergraph size. These facts strengthen its initialization
postcondition without strengthening the underlying copy procedure's contract. -/
theorem connChipCopy_torso_shape {S : SBDState} {t n : ℕ}
    {K : HGraph ℕ ℕ} {C vs : List ℕ}
    (hKC : K.edges = Finset.range C.length) (hC : C.Nodup)
    (hCS : C.toFinset = S.torsoEdgeSet t) (hv : (vs.take n).Nodup)
    (hvset : (vs.take n).toFinset = S.hg.toHGraph.edgeVerts C.toFinset)
    (hn : n = (S.hg.toHGraph.edgeVerts C.toFinset).card)
    (hverts : ∀ e ∈ K.edges, ∀ j ∈ K.inc e, j < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = S.hg.toHGraph.inc (C[i]'hi)) :
    n ≤ vs.length ∧ K.verts = Finset.range n ∧ K.size = (S.torsoHGraph t).size := by
  have hvlen := connChipCopy_vertex_length hv hvset hn
  have hCT : C.toFinset = (S.torsoHGraph t).edges := hCS
  have hVG : S.hg.toHGraph.edgeVerts C.toFinset = (S.torsoHGraph t).verts := by
    rw [hCS,SBDState.torsoHGraph_verts]
    rfl
  have hincT : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = (S.torsoHGraph t).inc (C[i]'hi) := by
    intro i hi
    have he : C[i] ∈ S.torsoEdgeSet t := hCS ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
    rw [SBDState.torsoHGraph_inc_of_mem he]
    exact hinc i hi
  exact ⟨hvlen,connChipCopy_compact_vertices hKC hCT hv hvlen
      (hn.trans (congrArg Finset.card hVG)) hverts hincT,
    connChipCopy_size_of_arrays hKC hCT hC hv hvlen hverts hincT⟩

end MinorDecomp
