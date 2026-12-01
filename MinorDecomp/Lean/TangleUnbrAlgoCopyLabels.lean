module

public import MinorDecomp.Lean.Superbranch

/-!
# Transferring unbreakability to a copied torso

The local store of Lemma 11.4 renumbers its edges and incident vertices. The
copying procedures give injective label maps and preserve each incidence set.
These facts preserve boundaries and their orders, so an unbreakable source
torso remains unbreakable in its copied store.
-/

public section

namespace MinorDecomp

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

end MinorDecomp
