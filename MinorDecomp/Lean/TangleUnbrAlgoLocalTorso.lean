module

public import MinorDecomp.Lean.SBDStore
import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Lean.TangleUnbrAlgoCopyLabels

/-!
# Moving local search bounds to the stored torso

The local edge labels name arena edges. The arena then names mathematical
torso edges by neighbours of the current tree node. Both vertex maps use
the original vertex IDs. Composing these existing maps proves that local
unbreakability and rank are exactly those of the represented torso, with no
new graph type or assumed graph-theoretic result.
-/

public section

namespace MinorDecomp

private theorem local_torso_maps {G K : HGraph ℕ ℕ} {S : SBDState}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    {em vm : ℕ → ℕ}
    (hEdges : K.edges.image em = S.torsoEdgeSet tN.val)
    (hEdgeInj : Set.InjOn em K.edges)
    (hInc : ∀ e ∈ K.edges, (K.inc e).image vm =
      (S.hg.toHGraph.inc (em e)).image (fun v => S.vGlob.getD v 0)) :
    let f := fun e => arenaEdgeNbr hVA.1 tN ht (em e)
    K.edges.image f = (hVA.1.toSBD.torso tN).edges ∧ Set.InjOn f K.edges ∧
      ∀ e ∈ K.edges, (K.inc e).image vm = (hVA.1.toSBD.torso tN).inc (f e) := by
  classical
  let f := fun e => arenaEdgeNbr hVA.1 tN ht (em e)
  have hE : K.edges.image f = (hVA.1.toSBD.torso tN).edges := by
    change K.edges.image ((arenaEdgeNbr hVA.1 tN ht) ∘ em) = _
    rw [← Finset.image_image,hEdges]
    exact arenaEdgeNbr_image_all hVA.1 ht
  have hEi : Set.InjOn f K.edges := by
    intro a ha b hb heq
    have ha' : em a ∈ S.torsoEdgeSet tN.val := hEdges ▸ Finset.mem_image_of_mem em ha
    have hb' : em b ∈ S.torsoEdgeSet tN.val := hEdges ▸ Finset.mem_image_of_mem em hb
    exact hEdgeInj ha hb (arenaEdgeNbr_injOn hVA.1 ht ha' hb' heq)
  have hI : ∀ e ∈ K.edges, (K.inc e).image vm = (hVA.1.toSBD.torso tN).inc (f e) := by
    intro e he
    have he' : em e ∈ S.torsoEdgeSet tN.val := hEdges ▸ Finset.mem_image_of_mem em he
    exact (hInc e he).trans (arena_inc_image_eq_adh hVA ht he')
  exact ⟨hE,hEi,hI⟩

/-- A local chip boundary and its mapped arena boundary have the same
original-vertex image. This connects the two new local boundary edges with
the two boundary edges installed by the stored split. -/
theorem connChipLocal_boundary_image {G K : HGraph ℕ ℕ} {S : SBDState}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    {em vm : ℕ → ℕ}
    (hEdges : K.edges.image em = S.torsoEdgeSet tN.val)
    (hEdgeInj : Set.InjOn em K.edges) (hVertexInj : Set.InjOn vm K.verts)
    (hInc : ∀ e ∈ K.edges, (K.inc e).image vm =
      (S.hg.toHGraph.inc (em e)).image (fun v => S.vGlob.getD v 0))
    {C : Finset ℕ} (hC : C ⊆ K.edges) :
    (K.bd C).image vm = (S.hg.toHGraph.bd (C.image em)).image (fun v => S.vGlob.getD v 0) := by
  classical
  have hMaps := local_torso_maps hVA ht hEdges hEdgeInj hInc
  have hCopy := connChipCopy_bd_image hMaps.1 hMaps.2.1 hVertexInj hMaps.2.2 hC
  have hArenaSub : C.image em ⊆ S.torsoEdgeSet tN.val := hEdges ▸ Finset.image_mono em hC
  have hArena := (arena_bd_image_eq_torso_bd hVA ht hArenaSub).2.2.1
  rw [Finset.image_image] at hArena
  exact hCopy.symm.trans hArena.symm

end MinorDecomp
