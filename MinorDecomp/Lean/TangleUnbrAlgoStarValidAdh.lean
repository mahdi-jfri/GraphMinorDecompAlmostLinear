module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInitDefs
import MinorDecomp.Lean.TangleUnbrAlgoStarTree
import MinorDecomp.Lean.TangleUnbrAlgoStarDegrees
import MinorDecomp.Lean.TangleUnbrAlgoStarAdhesions
import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData

/-!
# Adhesion accuracy of the initialized star

An edge from the center to a leaf separates exactly that leaf's original
hyperedge from the rest of the graph. Its mathematical adhesion is therefore
the singleton boundary of that original hyperedge. The arena loop stored
the corresponding source boundary mapped to original vertex labels, so a
boundary-preserving label map gives the required adhesion accuracy.
-/

public section

namespace MinorDecomp

/-- A valid initialized star has accurate adhesions when its source and
original hyperedge labels preserve singleton boundaries. -/
theorem ConnChipStarInitIn.result_validAdh {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hV : (x.result q).Valid G) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (hbd : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.bd {e}).image (fun v => (x.result q).vGlob.getD v 0) =
        G.bd {x.edgeLabels.getD e 0}) : (x.result q).ValidAdh G := by
  refine ⟨hV,fun te hte => ?_⟩
  obtain ⟨hpos,hle⟩ := (x.result_isActiveTE_iff h hS hlabels hTE).mp hte
  obtain ⟨e,rfl⟩ : ∃ e, te = e+1 := ⟨te-1,by wr_omega⟩
  have he : e < x.loop.m := by wr_omega
  dsimp only
  suffices key : ∀ u v : (x.result q).ActiveNode, u.1 = 0 → v.1 = e+1 →
      (((x.result q).teAdhSlots (e+1)).map (fun a => (x.result q).aVert.getD a 0)).toFinset =
        hV.toSBD.adh u v from
    key _ _ (x.result_centerEndpoint h hzeroN) (x.result_leafEndpoint h hS hlabels hTE he)
  intro u v hu hv
  have hadj : (x.result q).activeTree.Adj v u :=
    (x.result_adj_iff h hS hlabels hTE hzeroA hzeroN _ _).mpr (Or.inr ⟨by wr_omega,hu⟩)
  have hvdeg := x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN v (by wr_omega)
  have hsym : hV.toSBD.adh u v = hV.toSBD.adh v u := hV.toSBD.adh_symm hadj
  have hleaf : hV.toSBD.adh v u = G.bd {x.edgeLabels.getD e 0} := by
    unfold SuperbranchDecomp.adh
    rw [hV.toSBD.edgeSide_leaf hvdeg hadj]
    change G.bd {(x.result q).nLeafEdge.getD v.1 0} = _
    rw [hv,x.result_leafLabel h hS (by wr_omega) (by wr_omega)]
  have hI := x.result_arenaInv h hqi hV.toStructValid
  exact (hI.adhesion_image he).trans ((hbd e he).trans (hleaf.symm.trans hsym.symm))

/-- Accurate adhesions follow from the copy program's incidence-label data.
Singleton-boundary preservation is proved from that data, not assumed. -/
theorem ConnChipStarInitIn.result_validAdh_of_incidence_labels {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hV : (x.result q).Valid G) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hnd : x.edgeLabels.Nodup) (hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (hinj : Set.InjOn (fun v => (x.result q).vGlob.getD v 0) x.loop.src.toHGraph.verts)
    (hinc : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.inc e).image (fun v => (x.result q).vGlob.getD v 0) =
        G.inc (x.edgeLabels.getD e 0)) : (x.result q).ValidAdh G := by
  have hE : x.loop.src.toHGraph.edges.image (fun e => x.edgeLabels.getD e 0) = G.edges := by
    rw [hsrcE,← hlabels,connChipCopy_getD_image,hcover]
  have hei : Set.InjOn (fun e => x.edgeLabels.getD e 0) x.loop.src.toHGraph.edges := by
    rw [hsrcE,← hlabels]
    exact connChipCopy_getD_injOn hnd
  have hinc' : ∀ e ∈ x.loop.src.toHGraph.edges,
      (x.loop.src.toHGraph.inc e).image (fun v => (x.result q).vGlob.getD v 0) =
        G.inc (x.edgeLabels.getD e 0) := by
    intro e he
    rw [hsrcE,Finset.mem_range] at he
    exact hinc e he
  apply x.result_validAdh h hqi hV hS hlabels hN hTE hzeroA hzeroN
  intro e he
  have hs : ({e} : Finset ℕ) ⊆ x.loop.src.toHGraph.edges := by
    rw [Finset.singleton_subset_iff,hsrcE,Finset.mem_range]
    exact he
  have hb := connChipCopy_bd_image hE hei hinj hinc' hs
  simpa only [Finset.image_singleton] using hb.symm

end MinorDecomp
