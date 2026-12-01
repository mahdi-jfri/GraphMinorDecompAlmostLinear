module

public import MinorDecomp.Lean.TangleUnbrAlgoStarArenaMath

/-!
# Vertex labels in the initial star's arena

Every inserted arena incidence belongs to a singleton source boundary and
therefore to the source vertex set. This transfers the original-vertex map's
bounds and injectivity to the stored center torso. These are the vertex
conditions of the initial superbranch representation in Lemma 11.4.
-/

public section

namespace MinorDecomp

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

end MinorDecomp
