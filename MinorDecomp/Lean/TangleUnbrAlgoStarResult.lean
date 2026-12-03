module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInitDefs

/-!
# Exact arrays and arena invariant of the completed initial star

The composed initializer returns a physical store with its final header.
The unchanged-tree part of the arena-loop invariant identifies all its tree
arrays with the labelled star builder's arrays. The arena invariant also
holds of this physical store, rather than only the loop's ghost state.
These facts supply the array data used to prove semantic validity.
-/

public section

namespace MinorDecomp

/-- Expand the completed star into its labelled tree arrays, updated arena
and adhesion arrays, and final header. -/
theorem ConnChipStarInitIn.result_eq {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) :
    x.result q =
      { connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels with
        hg := q.S.hg
        teAdhHead := q.S.teAdhHead
        teAdhLen := q.S.teAdhLen
        aVert := q.S.aVert
        aNext := q.S.aNext
        nodeNext := x.loop.m+1
        teNext := x.loop.m+1
        adhNext := q.S.adhNext
        vNext := x.vertexLabels.length
        root := 0
        nSize := x.loop.S.nSize.set 0 (x.loop.m+q.S.adhNext-1) } := by
  unfold ConnChipStarInitIn.result
  rw [connChipStarLoopStored_eq h]
  rfl

/-- The original edge label of each leaf survives the arena loop and header
writes. -/
theorem ConnChipStarInitIn.result_leafLabel {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hN : x.edgeLabels.length+1 ≤ x.loop.S.capN) {i : ℕ} (hi : i < x.edgeLabels.length) :
    (x.result q).nLeafEdge.getD (i+1) 0 = x.edgeLabels.getD i 0 := by
  rw [x.result_eq h]
  exact connChipStarArrays_leafLabel hS hN hi

/-- The original vertex map survives the complete initial-star construction. -/
theorem ConnChipStarInitIn.result_vertexLabel {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) {i : ℕ} (hi : i < x.vertexLabels.length) :
    (x.result q).vGlob.getD i 0 = x.vertexLabels.getD i 0 := by
  rw [x.result_eq h]
  exact connChipStarArrays_vertexLabel x.loop.S x.edgeLabels x.vertexLabels hi

/-- The arena-loop invariant holds for the completed physical store once
its final structural validity and completion index have been established. -/
theorem ConnChipStarInitIn.result_arenaInv {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) :
    ConnChipStarArenaInv x.loop.src.toHGraph (x.result q) x.loop.m x.loop.S.hg.incNext := by
  have hI := h.2.1
  rw [hqi] at hI
  exact { hI with structural := hfinal }

/-- The center's stored size is its edge count plus the total singleton
boundary incidence count, as required by the stored torso representation. -/
theorem ConnChipStarInitIn.result_centerSize {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hS : x.loop.S.StructValid) (hN : x.loop.m+1 ≤ x.loop.S.capN) :
    (x.result q).nSize.getD 0 0 =
      x.loop.m + connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
  have hc : q.S.adhNext = 1 + connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
    simpa only [ConnChipStarInitIn.prepared,hqi] using h.2.1.cursor
  rw [x.result_eq h]
  change (x.loop.S.nSize.set 0 (x.loop.m+q.S.adhNext-1)).getD 0 0 = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_self (by rw [hS.len_nSize]; wr_omega),Option.getD_some]
  wr_omega

end MinorDecomp
