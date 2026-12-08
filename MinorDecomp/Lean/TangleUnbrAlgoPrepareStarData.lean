module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarDefs
public import MinorDecomp.Lean.TangleUnbrAlgoStarValid
public import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import MinorDecomp.Lean.LocalChipPick
import MinorDecomp.Lean.TDToSBDStarFin
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Copy-torso and prepare-star semantic data for `connChipPrepareStar`
-/

public section

namespace MinorDecomp
/-! ## StarCopyData -/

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

/-! ## StarCopyTorsoData -/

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

/-! ## PrepareStarData -/

/-- The actual copied arrays satisfy the semantic precondition of the
star allocation called by `connChipPrepareStar`. -/
theorem ConnChipPrepareStarIn.starInput_semantic {x : ConnChipPrepareStarIn}
    {copy : HGState} {vs bd : List ℕ} {n copyH starH : ℕ}
    (hSource : x.prep.init.S.hg.Valid)
    (hCS : x.prep.init.C.toFinset = x.prep.init.S.torsoEdgeSet x.prep.init.t)
    (hCsub : ∀ e ∈ x.prep.init.C, e ∈ x.prep.init.S.hg.toHGraph.edges)
    (hC : x.prep.init.C.Nodup)
    (hKC : copy.toHGraph.edges = Finset.range x.prep.init.C.length)
    (hv : (vs.take n).Nodup)
    (hvset : (vs.take n).toFinset = x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset)
    (hn : n = (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card)
    (hverts : ∀ e ∈ copy.toHGraph.edges, ∀ v ∈ copy.toHGraph.inc e, v < n)
    (hinc : ∀ i (hi : i < x.prep.init.C.length),
      (copy.toHGraph.inc i).image (fun j => vs.getD j 0) =
        x.prep.init.S.hg.toHGraph.inc (x.prep.init.C[i]'hi))
    (hN : x.prep.init.C.length+1 ≤ x.capN)
    (hTE : x.prep.init.C.length+2 ≤ x.capTE)
    (hE : x.prep.init.C.length ≤ x.capE)
    (hm : 3 ≤ x.prep.init.C.length)
    (hA : 1 ≤ x.capA) (hI : 1 ≤ x.capI)
    (hVG : x.prep.init.S.hg.capV ≤ x.capVG) :
    connChipStarSemanticData (x.prep.init.S.torsoHGraph x.prep.init.t)
      (x.starInput copy vs bd n copyH starH) := by
  have hTEpos : 1 ≤ x.capTE := by wr_omega
  have hStruct := connChipStar_empty_structValid x.capN x.capTE x.capA x.capV
    x.capE x.capI x.capVG hTEpos hA hI
  apply connChipStarSemanticData_of_torso_copy hStruct rfl hSource hCS hCsub rfl hC hKC
    hv hvset hn hverts hinc rfl
  · exact hN
  · exact hTE
  · exact hE
  · exact hm
  · exact hVG

/-- The caller's operational star conditions follow from raw capacities,
source size, buffer lengths and address bounds. The inverse-label prefix
stays immutable and may be shorter than its enclosing copied array. -/
theorem ConnChipPrepareStarIn.starInput_conditions {w : ℕ} {x : ConnChipPrepareStarIn}
    {copy : HGState} {vs bd : List ℕ}
    {n copyH starH edgeP labelP singleP vP bP mapP hdr : ℕ}
    (hcopy : copy.Valid)
    (hKC : copy.toHGraph.edges = Finset.range x.prep.init.C.length)
    (hvlen : n ≤ vs.length) (hcapV : copy.capV = n)
    (hsize : copy.toHGraph.size = (x.prep.init.S.torsoHGraph x.prep.init.t).size)
    (hm : 1 ≤ x.prep.init.C.length)
    (hN : x.prep.init.C.length+1 ≤ x.capN)
    (hTE : x.prep.init.C.length+2 ≤ x.capTE)
    (hE : x.prep.init.C.length ≤ x.capE) (hV : n ≤ x.capV)
    (hI : 1+(x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.capI)
    (hA : 1+(x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.capA)
    (hBuffers : (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.vertices.length ∧
      (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ bd.length ∧
      (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.mapped.length)
    (hSrcSpace : copyH+hgSpace copy.capV copy.capE copy.capI < 2^w)
    (hDstSpace : starH+x.starSpace < 2^w) (hGmW : x.gmP + x.capVG < 2^w)
    (hmWord : 2*x.prep.init.C.length+5 < 2^w)
    (hSlotsWord : x.capI+x.capE+3 < 2^w)
    (hBufWords : edgeP+x.prep.init.C.length < 2^w ∧ labelP+vs.length < 2^w ∧
      singleP+1 < 2^w ∧ vP+x.vertices.length < 2^w ∧
      bP+bd.length < 2^w ∧ mapP+x.mapped.length < 2^w ∧ hdr+2 < 2^w) :
    connChipStarInitConditions w (x.starInput copy vs bd n copyH starH)
      edgeP labelP singleP vP bP mapP hdr := by
  have hVL : (vs.take n).length = n := by
    rw [List.length_take,Nat.min_eq_left hvlen]
  have hI' : 1+copy.toHGraph.size ≤ x.capI := by rwa [hsize]
  have hA' : 1+copy.toHGraph.size ≤ x.capA := by rwa [hsize]
  have hBuffers' : copy.toHGraph.size ≤ x.vertices.length ∧
      copy.toHGraph.size ≤ bd.length ∧ copy.toHGraph.size ≤ x.mapped.length := by
    rwa [hsize]
  have hV' : (vs.take n).length ≤ x.capV := by rwa [hVL]
  have hSrcV : copy.capV ≤ x.capV := by rwa [hcapV]
  have hPrefixWord : labelP+(vs.take n).length < 2^w := by
    rw [hVL]
    exact lt_of_le_of_lt (Nat.add_le_add_left hvlen _) hBufWords.2.1
  exact connChipStarInitConditions_of_size hcopy hKC rfl rfl rfl hm rfl hN hTE hE
    hV' hSrcV hI' hA' hBuffers' hSrcSpace hDstSpace hGmW hmWord hSlotsWord
    ⟨hBufWords.1,hPrefixWord,hBufWords.2.2⟩

end MinorDecomp
