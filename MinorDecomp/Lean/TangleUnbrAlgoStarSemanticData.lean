module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInitDefs
import MinorDecomp.Lean.TangleUnbrAlgoStarValid
import MinorDecomp.Lean.TangleUnbrAlgoStarResult
import MinorDecomp.Lean.TangleUnbrAlgoStarValidAdh

/-!
# Input labels for the semantically valid initial-star builder

The semantic specification uses the actual edge and inverse vertex arrays
returned by torso copying. The edge list enumerates the original edges,
and each copied incidence set maps to the incidences of its original label.
The original vertex map is injective and fits its capacity. Fresh zero
arrays give the initial tree flags and list terminators. These are input
data conditions, and the verified initializer's output then has accurate
stored superbranch-decomposition semantics.
-/

@[expose] public section

namespace MinorDecomp

/-- Data and capacity conditions for interpreting the initialized star as
a decomposition of the original hypergraph `G`. -/
def connChipStarSemanticData (G : HGraph ℕ ℕ) (x : ConnChipStarInitIn) : Prop :=
  x.loop.S.StructValid ∧ x.edgeLabels.length = x.loop.m ∧ x.edgeLabels.toFinset = G.edges ∧
  x.edgeLabels.Nodup ∧ x.loop.src.toHGraph.edges = Finset.range x.loop.m ∧
  x.loop.m+1 ≤ x.loop.S.capN ∧ x.loop.m+2 ≤ x.loop.S.capTE ∧
  x.loop.m ≤ x.loop.S.hg.capE ∧ 3 ≤ x.loop.m ∧
  x.loop.S.nActive = List.replicate x.loop.S.capN 0 ∧
  x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0 ∧
  x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0 ∧
  x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0 ∧
  x.loop.S.nIsLeaf.getD 0 0 = 0 ∧ x.loop.S.nParEdge.getD 0 0 = 0 ∧
  Set.InjOn (fun v => x.vertexLabels.getD v 0) x.loop.src.toHGraph.verts ∧
  (∀ v ∈ x.loop.src.toHGraph.verts,
    v < x.vertexLabels.length ∧ x.vertexLabels.getD v 0 < x.loop.S.capVG) ∧
  (∀ e < x.loop.m,
    (x.loop.src.toHGraph.inc e).image (fun v => x.vertexLabels.getD v 0) =
      G.inc (x.edgeLabels.getD e 0)) ∧
  x.vertexLabels.length = x.loop.src.toHGraph.verts.card

/-- The actual copied incidence arrays suffice for full stored validity and
adhesion accuracy of the verified initializer's output. -/
theorem ConnChipStarInitIn.result_validAdh_of_data {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (hd : connChipStarSemanticData G x)
    (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) : (x.result q).ValidAdh G := by
  rcases hd with ⟨hS,hlabels,hcover,hnd,hsrcE,hN,hTE,hE,hm,hzeroA,hzeroHN,
    hzeroP,hzeroNx,hzeroIL,hzeroPar,hinj,hbound,hinc,_hcompact⟩
  have hmap : ∀ v ∈ x.loop.src.toHGraph.verts,
      (x.result q).vGlob.getD v 0 = x.vertexLabels.getD v 0 :=
    fun v hv => x.result_vertexLabel h (hbound v hv).1
  have hcapVG : (x.result q).capVG = x.loop.S.capVG := by rw [x.result_eq h]; rfl
  have hinj' : Set.InjOn (fun v => (x.result q).vGlob.getD v 0) x.loop.src.toHGraph.verts := by
    intro v hv w hw heq
    apply hinj hv hw
    change (x.result q).vGlob.getD v 0 = (x.result q).vGlob.getD w 0 at heq
    change x.vertexLabels.getD v 0 = x.vertexLabels.getD w 0
    rwa [hmap v hv,hmap w hw] at heq
  have hbound' : ∀ v ∈ x.loop.src.toHGraph.verts,
      v < x.vertexLabels.length ∧ (x.result q).vGlob.getD v 0 < (x.result q).capVG := by
    intro v hv
    rw [hmap v hv,hcapVG]
    exact hbound v hv
  have hinc' : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.inc e).image (fun v => (x.result q).vGlob.getD v 0) =
        G.inc (x.edgeLabels.getD e 0) := by
    intro e he
    rw [← hinc e he]
    apply Finset.image_congr
    intro v hv
    have heG : e ∈ x.loop.src.toHGraph.edges := by rw [hsrcE]; exact Finset.mem_range.mpr he
    exact hmap v (x.loop.src.toHGraph.inc_subset_verts heG hv)
  have hV := x.result_valid h hqi hfinal hS hlabels hcover hnd hsrcE hN hTE hE hm
    hzeroA hzeroHN hzeroP hzeroNx hzeroIL hzeroPar hinj' hbound'
  exact x.result_validAdh_of_incidence_labels h hqi hV hS hlabels hcover hnd hsrcE hN hTE
    hzeroA hzeroHN hinj' hinc'

end MinorDecomp
