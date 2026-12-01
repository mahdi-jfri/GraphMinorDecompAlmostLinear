module

public import MinorDecomp.Lean.TangleUnbrAlgoStarCopyData
public import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso

/-!
# Semantic star input for a copied stored torso

The local-copy specification describes incidences and inverse vertex labels
relative to the original arena. Restricting that arena to the selected torso
keeps those incidences. The original hypergraph for the star builder is this
restricted torso, whose vertices are bounded by the original arena's vertex
capacity. This file applies the generic copy-label bridge to those exact
postconditions of the stored-torso copying program.
-/

public section

namespace MinorDecomp

/-- Copying one stored torso supplies the semantic data of its initial star.
The fresh destination's original-label capacity covers the source arena IDs. -/
theorem connChipStarSemanticData_of_torso_copy {S : SBDState} {t : ℕ}
    {x : ConnChipStarInitIn} {vs : List ℕ} {n : ℕ} (hS : x.loop.S.StructValid)
    (hFresh : x.loop.S = emptySBDState x.loop.S.capN x.loop.S.capTE x.loop.S.capA
      x.loop.S.hg.capV x.loop.S.hg.capE x.loop.S.hg.capI x.loop.S.capVG)
    (hsource : S.hg.Valid) (hCS : x.edgeLabels.toFinset = S.torsoEdgeSet t)
    (hCsub : ∀ e ∈ x.edgeLabels, e ∈ S.hg.toHGraph.edges)
    (hlabels : x.edgeLabels.length = x.loop.m) (hnd : x.edgeLabels.Nodup)
    (hKC : x.loop.src.toHGraph.edges = Finset.range x.edgeLabels.length)
    (hv : (vs.take n).Nodup)
    (hvset : (vs.take n).toFinset = S.hg.toHGraph.edgeVerts x.edgeLabels.toFinset)
    (hn : n = (S.hg.toHGraph.edgeVerts x.edgeLabels.toFinset).card)
    (hverts : ∀ e ∈ x.loop.src.toHGraph.edges, ∀ v ∈ x.loop.src.toHGraph.inc e, v < n)
    (hinc : ∀ i (hi : i < x.edgeLabels.length),
      (x.loop.src.toHGraph.inc i).image (fun j => vs.getD j 0) = S.hg.toHGraph.inc (x.edgeLabels[i]'hi))
    (hvertexLabels : x.vertexLabels = vs.take n)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hE : x.loop.m ≤ x.loop.S.hg.capE) (hm : 3 ≤ x.loop.m)
    (hVG : S.hg.capV ≤ x.loop.S.capVG) : connChipStarSemanticData (S.torsoHGraph t) x := by
  have hvlen := connChipCopy_vertex_length hv hvset hn
  have hVertEq : S.hg.toHGraph.edgeVerts x.edgeLabels.toFinset = (S.torsoHGraph t).verts := by
    rw [hCS,SBDState.torsoHGraph_verts]
    rfl
  have hcover : x.edgeLabels.toFinset = (S.torsoHGraph t).edges := hCS
  have hvset' := hvset.trans hVertEq
  have hn' := hn.trans (congrArg Finset.card hVertEq)
  have hinc' : ∀ i (hi : i < x.edgeLabels.length),
      (x.loop.src.toHGraph.inc i).image (fun j => vs.getD j 0) =
        (S.torsoHGraph t).inc (x.edgeLabels[i]'hi) := by
    intro i hi
    have he : x.edgeLabels[i] ∈ S.torsoEdgeSet t :=
      hCS ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
    rw [SBDState.torsoHGraph_inc_of_mem he]
    exact hinc i hi
  apply connChipStarSemanticData_of_copy hS hFresh hlabels hcover hnd hKC hv hvlen hvset' hn'
    hverts hinc' hvertexLabels hN hTE hE hm
  intro v hvG
  obtain ⟨e,he,hve⟩ := HGraph.mem_verts.mp hvG
  have heC : e ∈ x.edgeLabels := List.mem_toFinset.mp (hCS.symm ▸ he)
  have heHG := hCsub e heC
  obtain ⟨heLt,ha⟩ := hsource.mem_edges_iff.mp heHG
  rw [SBDState.torsoHGraph_inc_of_mem he] at hve
  change v ∈ ((S.hg.eSlots e).map (fun s => S.hg.incV.getD s 0)).toFinset at hve
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hve)
  have hvLt := (((hsource.eSLL e (lt_of_lt_of_le heLt hsource.edgeNext_le)).1 ha).2.2.2 s hs).2
  exact lt_of_lt_of_le hvLt hVG

end MinorDecomp
