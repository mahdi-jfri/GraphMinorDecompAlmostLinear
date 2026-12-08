module

public import MinorDecomp.Lean.Superbranch
public import MinorDecomp.Lean.HGraphDelBd
public import MinorDecomp.Lean.SBDReplaceHelpers
public import MinorDecomp.Lean.SBDStore
import Mathlib.Data.List.GetD
import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Label-copy, compactness, torso-copy, and local-torso lemmas for Lemma 11.4
-/

public section

namespace MinorDecomp
/-! ## CopyLabels -/

variable {V W E F : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
/-- Incident vertices are carried by the vertex labels when each copied
edge has the incidence set of its source label. -/
theorem connChipCopy_edgeVerts_image {K : HGraph V E} {G : HGraph W F} {em : E → F} {vm : V → W}
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {A : Finset E} (hA : A ⊆ K.edges) :
    G.edgeVerts (A.image em) = (K.edgeVerts A).image vm := by
  ext v
  constructor
  · rintro hv
    obtain ⟨e, he, hv⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    rw [← hinc a (hA ha)] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨u, HGraph.mem_edgeVerts.mpr ⟨a, ha, hu⟩, rfl⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, hu⟩ := HGraph.mem_edgeVerts.mp hu
    exact HGraph.mem_edgeVerts.mpr ⟨em a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      hinc a (hA ha) ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

omit [DecidableEq V] [DecidableEq W] in
/-- The complementary edge side is carried by injective edge labels. -/
theorem connChipCopy_compl_image {K : HGraph V E} {G : HGraph W F} {em : E → F}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    {A : Finset E} (hA : A ⊆ K.edges) :
    G.compl (A.image em) = (K.compl A).image em := by
  unfold HGraph.compl
  rw [Finset.image_sdiff_of_injOn hei hA, hE]

/-- Boundary vertices are carried by injective vertex labels. -/
theorem connChipCopy_bd_image {K : HGraph V E} {G : HGraph W F} {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {A : Finset E} (hA : A ⊆ K.edges) :
    G.bd (A.image em) = (K.bd A).image vm := by
  have hAE : A.image em ⊆ G.edges := hE ▸ Finset.image_mono em hA
  rw [G.bd_eq_inter hAE, K.bd_eq_inter hA, connChipCopy_compl_image hE hei hA,
    connChipCopy_edgeVerts_image hinc hA,
    connChipCopy_edgeVerts_image hinc (K.compl_subset A)]
  symm
  apply Finset.image_inter_of_injOn
  exact hvi.mono (Set.union_subset (K.edgeVerts_subset_verts hA)
    (K.edgeVerts_subset_verts (K.compl_subset A)))

/-- Orders of edge separations are unchanged by the copy's labels. -/
theorem connChipCopy_lam_image {K : HGraph V E} {G : HGraph W F} {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {A : Finset E} (hA : A ⊆ K.edges) : G.lam (A.image em) = K.lam A := by
  unfold HGraph.lam
  rw [connChipCopy_bd_image hE hei hvi hinc hA]
  exact Finset.card_image_of_injOn (hvi.mono (K.bd_subset_verts A))

/-- The unbreakability precondition of Lemma 11.4 transfers from a torso to
its independently stored copy using the labels returned by the copy program. -/
theorem connChipCopy_isUnbreakable {K : HGraph V E} {G : HGraph W F} {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {s k : ℕ} (hun : G.IsUnbreakable s k) : K.IsUnbreakable s k := by
  have hcard (B : Finset E) (hB : B ⊆ K.edges) :
      (G.edgeVerts (B.image em)).card = (K.edgeVerts B).card := by
    rw [connChipCopy_edgeVerts_image hinc hB]
    exact Finset.card_image_of_injOn (hvi.mono (K.edgeVerts_subset_verts hB))
  intro A hA hord
  have hAE : A.image em ⊆ G.edges := hE ▸ Finset.image_mono em hA
  have hlam := connChipCopy_lam_image hE hei hvi hinc hA
  rcases hun (A.image em) hAE (by omega) with h | h
  · left
    rw [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hAE), hcard A hA] at h
    rw [Finset.inter_eq_left.mpr (K.edgeVerts_subset_verts hA)]
    exact h
  · right
    rw [connChipCopy_compl_image hE hei hA] at h
    have hBC : (K.compl A).image em ⊆ G.edges := hE ▸ Finset.image_mono em (K.compl_subset A)
    rw [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hBC), hcard _ (K.compl_subset A)] at h
    rw [Finset.inter_eq_left.mpr (K.edgeVerts_subset_verts (K.compl_subset A))]
    exact h

omit [DecidableEq E] in
/-- Copying incidence sets through injective vertex labels does not increase
the hypergraph rank. -/
theorem connChipCopy_rank_le {K : HGraph V E} {G : HGraph W F} {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e)) : K.rank ≤ G.rank := by
  apply Finset.sup_le
  intro e he
  have heG : em e ∈ G.edges := hE ▸ Finset.mem_image.mpr ⟨e, he, rfl⟩
  calc (K.inc e).card = ((K.inc e).image vm).card :=
        (Finset.card_image_of_injOn (hvi.mono (K.inc_subset_verts he))).symm
       _ = (G.inc (em e)).card := congrArg Finset.card (hinc e he)
       _ ≤ G.rank := Finset.le_sup (f := fun a => (G.inc a).card) heG

/-! ## CopyLabelData -/

/-- Indices of a duplicate-free array label distinct entries. -/
theorem connChipCopy_getD_injOn {xs : List ℕ} (hxs : xs.Nodup) :
    Set.InjOn (fun i => xs.getD i 0) (Finset.range xs.length) := by
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hinj := List.nodup_iff_injective_getElem.mp hxs
  have hEq := hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) (by
    simpa only [List.getElem_eq_getD 0] using hij)
  exact congrArg Fin.val hEq

/-- The labels of all valid array indices are exactly the array's entries. -/
theorem connChipCopy_getD_image (xs : List ℕ) :
    (Finset.range xs.length).image (fun i => xs.getD i 0) = xs.toFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    rw [List.mem_toFinset, List.getD_eq_getElem xs 0 hi']
    exact List.getElem_mem hi'
  · intro hx
    obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by
      rw [List.getD_eq_getElem xs 0 hi]; exact hEq⟩

/-- The used inverse vertex prefix labels the copied incident vertices
injectively. No claim is made about unused array entries. -/
theorem connChipCopy_vertex_injOn {K : HGraph ℕ ℕ} {vs : List ℕ} {vLen : ℕ}
    (hnd : (vs.take vLen).Nodup) (hlen : vLen ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ j ∈ K.inc e, j < vLen) :
    Set.InjOn (fun j => vs.getD j 0) K.verts := by
  have hbound {j : ℕ} (hj : j ∈ K.verts) : j < vLen := by
    obtain ⟨e, he, hj⟩ := HGraph.mem_verts.mp hj
    exact hverts e he j hj
  intro i hi j hj hij
  have hi' : i < (vs.take vLen).length := by rw [List.length_take]; have := hbound hi; omega
  have hj' : j < (vs.take vLen).length := by rw [List.length_take]; have := hbound hj; omega
  apply connChipCopy_getD_injOn hnd (Finset.mem_range.mpr hi') (Finset.mem_range.mpr hj')
  change (vs.take vLen).getD i 0 = (vs.take vLen).getD j 0
  rw [List.getD_eq_getElem (vs.take vLen) 0 hi', List.getD_eq_getElem (vs.take vLen) 0 hj', List.getElem_take, List.getElem_take,
    List.getElem_eq_getD 0, List.getElem_eq_getD 0]
  exact hij

/-- The array postconditions of the local-copy program suffice to transfer
unbreakability from the labelled torso to the independently stored graph. -/
theorem connChipCopy_unbreakable_of_arrays {K G : HGraph ℕ ℕ} {C vs : List ℕ} {vLen s k : ℕ}
    (hKC : K.edges = Finset.range C.length) (hCG : C.toFinset = G.edges) (hC : C.Nodup)
    (hv : (vs.take vLen).Nodup) (hvlen : vLen ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ j ∈ K.inc e, j < vLen)
    (hinc : ∀ i (hi : i < C.length), (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi))
    (hun : G.IsUnbreakable s k) : K.IsUnbreakable s k := by
  have hE : K.edges.image (fun i => C.getD i 0) = G.edges := by
    rw [hKC, connChipCopy_getD_image, hCG]
  have hei : Set.InjOn (fun i => C.getD i 0) K.edges := by
    rw [hKC]
    exact connChipCopy_getD_injOn hC
  have hvi := connChipCopy_vertex_injOn hv hvlen hverts
  apply connChipCopy_isUnbreakable hE hei hvi
  · intro e he
    have he' : e < C.length := Finset.mem_range.mp (hKC ▸ he)
    rw [List.getD_eq_getElem C 0 he']
    exact hinc e he'
  · exact hun

/-! ## CopyCompact -/

/-- The copy's vertex indices are exactly the valid inverse-prefix indices.
All hypotheses are array and incidence postconditions of torso copying. -/
theorem connChipCopy_compact_vertices {K G : HGraph ℕ ℕ} {C vs : List ℕ} {n : ℕ}
    (hKC : K.edges = Finset.range C.length) (hCG : C.toFinset = G.edges)
    (hv : (vs.take n).Nodup) (hvlen : n ≤ vs.length)
    (hn : n = G.verts.card)
    (hverts : ∀ e ∈ K.edges, ∀ v ∈ K.inc e, v < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi)) :
    K.verts = Finset.range n := by
  have hE : K.edges.image (fun i => C.getD i 0) = G.edges := by
    rw [hKC,connChipCopy_getD_image,hCG]
  have hinc' : ∀ e ∈ K.edges, (K.inc e).image (fun j => vs.getD j 0) = G.inc (C.getD e 0) := by
    intro e he
    have he' : e < C.length := by rw [hKC,Finset.mem_range] at he; exact he
    rw [List.getD_eq_getElem _ _ he']
    exact hinc e he'
  have hvi := connChipCopy_vertex_injOn hv hvlen hverts
  have hmap : G.verts = K.verts.image (fun j => vs.getD j 0) := by
    have hh := connChipCopy_edgeVerts_image hinc' (A := K.edges) (Finset.Subset.refl _)
    rw [hE] at hh
    exact hh
  have hc : K.verts.card = n := by
    rw [hmap,Finset.card_image_of_injOn hvi] at hn
    exact hn.symm
  have hsub : K.verts ⊆ Finset.range n := by
    intro v hv
    obtain ⟨e,he,hve⟩ := HGraph.mem_verts.mp hv
    exact Finset.mem_range.mpr (hverts e he v hve)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_range,hc]

/-- The used inverse prefix has exactly one entry for each copied vertex. -/
theorem connChipCopy_prefix_length {K : HGraph ℕ ℕ} {vs : List ℕ} {n : ℕ}
    (hvlen : n ≤ vs.length) (hcompact : K.verts = Finset.range n) :
    (vs.take n).length = K.verts.card := by
  rw [List.length_take,Nat.min_eq_left hvlen,hcompact,Finset.card_range]

/-- Restricting an inverse vertex array to its used prefix keeps its values
at every copied vertex. -/
theorem connChipCopy_prefix_getD {K : HGraph ℕ ℕ} {vs : List ℕ} {n : ℕ}
    (hvlen : n ≤ vs.length) (hcompact : K.verts = Finset.range n)
    {v : ℕ} (hv : v ∈ K.verts) : (vs.take n).getD v 0 = vs.getD v 0 := by
  have hvn : v < n := by rw [hcompact,Finset.mem_range] at hv; exact hv
  rw [List.getD_eq_getElem _ _ (by rw [List.length_take,Nat.min_eq_left hvlen]; exact hvn),
    List.getElem_take,List.getElem_eq_getD 0]

/-! ## CopySize -/

/-- Incidence-preserving injective labels preserve the hypergraph's size. -/
theorem connChipCopy_size {K G : HGraph ℕ ℕ} {em vm : ℕ → ℕ}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e)) : K.size = G.size := by
  symm
  unfold HGraph.size
  rw [← hE,Finset.card_image_of_injOn hei,Finset.sum_image hei]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [← hinc e he,Finset.card_image_of_injOn (hvi.mono (K.inc_subset_verts he))]

/-- The actual copied edge and inverse-vertex arrays prove exact size
preservation without adding a size claim to the copying contract. -/
theorem connChipCopy_size_of_arrays {K G : HGraph ℕ ℕ} {C vs : List ℕ} {n : ℕ}
    (hKC : K.edges = Finset.range C.length) (hCG : C.toFinset = G.edges) (hC : C.Nodup)
    (hv : (vs.take n).Nodup) (hvlen : n ≤ vs.length)
    (hverts : ∀ e ∈ K.edges, ∀ v ∈ K.inc e, v < n)
    (hinc : ∀ i (hi : i < C.length),
      (K.inc i).image (fun j => vs.getD j 0) = G.inc (C[i]'hi)) : K.size = G.size := by
  have hE : K.edges.image (fun i => C.getD i 0) = G.edges := by
    rw [hKC,connChipCopy_getD_image,hCG]
  have hei : Set.InjOn (fun i => C.getD i 0) K.edges := by
    rw [hKC]
    exact connChipCopy_getD_injOn hC
  apply connChipCopy_size hE hei (connChipCopy_vertex_injOn hv hvlen hverts)
  intro e he
  have he' : e < C.length := by rw [hKC,Finset.mem_range] at he; exact he
  rw [List.getD_eq_getElem _ _ he']
  exact hinc e he'

/-! ## CopyTorso -/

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

/-! ## LocalTorso -/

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
