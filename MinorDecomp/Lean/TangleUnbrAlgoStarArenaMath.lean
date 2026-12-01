module

public import MinorDecomp.Lean.TangleUnbrAlgoStarDLL
public import MinorDecomp.Lean.TangleUnbrAlgoStarEdges
public import MinorDecomp.Lean.TangleUnbrAlgoStarNodes

/-!
# The initial star's center torso and its size

The center owns all initial arena edges, each exactly once. Its stored size
is its degree plus the sum of the stored adhesion lengths. These statements
follow from the recovered half-edge traversal, the arena ownership array,
and the exact arena-loop invariant.
-/

public section

namespace MinorDecomp

/-- The center's torso slice is exactly the complete initial arena edge set. -/
theorem ConnChipStarInitIn.result_centerTorsoEdgeSet {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (x.result q).torsoEdgeSet 0 = Finset.range x.loop.m := by
  ext e
  rw [SBDState.torsoEdgeSet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    rw [x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx,List.mem_map] at ha
    obtain ⟨i,hi,rfl⟩ := ha
    have hi' := List.mem_range.mp hi
    rw [x.result_centerArenaEdge h hS hlabels hTE hi'] at he
    exact Finset.mem_range.mpr (he ▸ hi')
  · intro he
    have he' := Finset.mem_range.mp he
    refine ⟨2*(e+1),?_,x.result_centerArenaEdge h hS hlabels hTE he'⟩
    rw [x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx]
    exact List.mem_map.mpr ⟨e,List.mem_range.mpr he',rfl⟩

/-- The sum of the center's stored adhesion lengths is the accumulated
singleton-boundary incidence count. -/
theorem ConnChipStarInitIn.result_centerAdhesionSum {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (((x.result q).nodeHalfEdges 0).map fun a =>
      (x.result q).teAdhLen.getD ((x.result q).hEdge.getD a 0) 0).sum =
        connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
  have hI := x.result_arenaInv h hqi hfinal
  rw [x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx,List.map_map]
  have heq : (List.range x.loop.m).map (fun e =>
      (x.result q).teAdhLen.getD ((x.result q).hEdge.getD (2*(e+1)) 0) 0) =
      (List.range x.loop.m).map (fun e => x.loop.src.toHGraph.lam {e}) := by
    apply List.map_congr_left
    intro e he
    have he' := List.mem_range.mp he
    rw [x.result_centerEdge h hS hlabels hTE he',hI.adhesionLen e he']
  change ((List.range x.loop.m).map (fun e =>
    (x.result q).teAdhLen.getD ((x.result q).hEdge.getD (2*(e+1)) 0) 0)).sum = _
  rw [heq]
  unfold connChipStarAdhSum
  simpa only [List.toFinset_range] using (List.sum_toFinset _ (List.nodup_range (n := x.loop.m))).symm

/-- The initial center's stored size meets the node-size equation of the
stored superbranch decomposition. -/
theorem ConnChipStarInitIn.result_node_size_center {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0) :
    (x.result q).nSize.getD 0 0 = (x.result q).nDeg.getD 0 0 +
      (((x.result q).nodeHalfEdges 0).map fun a =>
        (x.result q).teAdhLen.getD ((x.result q).hEdge.getD a 0) 0).sum := by
  rw [x.result_centerSize h hqi hS hN,x.result_centerDegree h hS hlabels hN,
    x.result_centerAdhesionSum h hqi hfinal hS hlabels hN hTE hm hzeroP hzeroNx]

end MinorDecomp
