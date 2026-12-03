module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitKeep
public import MinorDecomp.Lean.TangleUnbrAlgoStoredQueue
public import MinorDecomp.Lean.TangleUnbrAlgoQueueCost
import MinorDecomp.Lean.DownWLSide
import MinorDecomp.Lean.UpWL
import MinorDecomp.Lean.SBDSplitValid
import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Lean.TangleUnbrAlgoLocalTorso
import MinorDecomp.Lean.TangleUnbrAlgoSplitEdges
import MinorDecomp.Lean.TangleUnbrAlgoSplitIncidence
import MinorDecomp.Lean.TangleUnbrAlgoCopyLabels
import MinorDecomp.Lean.TangleUnbrAlgoSplitData

/-!
# Loop invariants for Korhonen's Lemma 11.4

This file proves the mathematical invariants maintained across every iteration of the chipping loop
in **Korhonen, Lemma 11.4**:

1. **Relabeling invariance of connchips and doubly well-linkedness** (`connChipCopy_isConnChip_iff`,
   `connChipCopy_isDoublyWellLinked_iff`): a local hypergraph `K` and its stored torso
   `S.torsoHGraph t` (or abstract torso `hVA.1.toSBD.torso tN`) have the exact same connchips and
   doubly well-linked sets under the forward edge bijection `F` and injective vertex map `vm`.
2. **Queue coverage across a split** (`SBDState.ConnChipQueueCovered.split_update`):
   splitting internal node `t` along a doubly well-linked chip `C_ar` and appending `(t, pArena)`
   plus `(tC, e)` for every edge `e` of the new child torso preserves `S.ConnChipQueueCovered s k Q`
   (by Lemma 11.3, `HGraph.isConnChip_of_contractSet`).
3. **Claim 1 across a split** (`SBDState.AllIntSepDWL.split`):
   every internal separation of `S` stays doubly well-linked in `G` (by Lemma 6.3,
   `SuperbranchDecomp.expandTorso_isWellLinked_of_mem`) and of order at most `max (k - 1) r`.
4. **Termination bound on splits** (`SBDState.Valid.intNodeCount_le`):
   every valid SBD of `G` has at most `|E(G)|` internal nodes, and each split adds one active
   internal node, bounding total splits by `|E(G)|`.
-/

@[expose] public section

open Finset

namespace MinorDecomp

/-! ## Relabeling invariance for well-linkedness and connchips -/

section Relabel

variable {V W E F : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]

lemma connChipCopy_isWellLinked_iff {K : HGraph V E} {G : HGraph W F}
    {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {C : Finset E} (hC : C ⊆ K.edges) :
    K.IsWellLinked C ↔ G.IsWellLinked (C.image em) := by
  classical
  have hpull : ∀ B ⊆ C.image em,
      ∃ A ⊆ C, A.image em = B := by
    intro B hB
    refine ⟨C.filter (fun e => em e ∈ B), Finset.filter_subset _ _, ?_⟩
    ext f
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, hf⟩, rfl⟩; exact hf
    · intro hf
      obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp (hB hf)
      exact ⟨e, ⟨heC, hf⟩, rfl⟩
  constructor
  · intro hwl B₁ B₂ hu hdisj
    obtain ⟨A₁, hA₁, hA₁_eq⟩ := hpull B₁ (hu ▸ Finset.subset_union_left)
    obtain ⟨A₂, hA₂, hA₂_eq⟩ := hpull B₂ (hu ▸ Finset.subset_union_right)
    have hAu : A₁ ∪ A₂ = C := by
      apply Finset.Subset.antisymm (Finset.union_subset hA₁ hA₂)
      intro e heC
      have hmem : em e ∈ B₁ ∪ B₂ := hu.symm ▸ Finset.mem_image_of_mem em heC
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨e₁, he₁, heq⟩ := Finset.mem_image.mp (hA₁_eq.symm ▸ h1)
        have := hei (hC (hA₁ he₁)) (hC heC) heq
        exact Finset.mem_union_left _ (this ▸ he₁)
      · obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp (hA₂_eq.symm ▸ h2)
        have := hei (hC (hA₂ he₂)) (hC heC) heq
        exact Finset.mem_union_right _ (this ▸ he₂)
    have hAdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact Finset.disjoint_left.mp hdisj
        (hA₁_eq ▸ Finset.mem_image_of_mem em h1)
        (hA₂_eq ▸ Finset.mem_image_of_mem em h2)
    have h := hwl A₁ A₂ hAu hAdisj
    rw [← connChipCopy_lam_image hE hei hvi hinc hC,
      ← connChipCopy_lam_image hE hei hvi hinc (hA₁.trans hC),
      ← connChipCopy_lam_image hE hei hvi hinc (hA₂.trans hC),
      hA₁_eq, hA₂_eq] at h
    exact h
  · intro hwl A₁ A₂ hu hdisj
    have hA₁ : A₁ ⊆ K.edges := (hu ▸ Finset.subset_union_left).trans hC
    have hA₂ : A₂ ⊆ K.edges := (hu ▸ Finset.subset_union_right).trans hC
    have hBu : A₁.image em ∪ A₂.image em = C.image em := by rw [← Finset.image_union, hu]
    have hBdisj : Disjoint (A₁.image em) (A₂.image em) := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
      have := hei (hA₂ ha₂) (hA₁ ha₁) heq
      exact Finset.disjoint_left.mp hdisj ha₁ (this ▸ ha₂)
    have h := hwl (A₁.image em) (A₂.image em) hBu hBdisj
    rw [connChipCopy_lam_image hE hei hvi hinc hC,
      connChipCopy_lam_image hE hei hvi hinc hA₁,
      connChipCopy_lam_image hE hei hvi hinc hA₂] at h
    exact h

lemma connChipCopy_isDoublyWellLinked_iff {K : HGraph V E} {G : HGraph W F}
    {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {C : Finset E} (hC : C ⊆ K.edges) :
    K.IsDoublyWellLinked C ↔ G.IsDoublyWellLinked (C.image em) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(connChipCopy_isWellLinked_iff hE hei hvi hinc hC).mp h1, ?_⟩
    rw [connChipCopy_compl_image hE hei hC]
    exact (connChipCopy_isWellLinked_iff hE hei hvi hinc (K.compl_subset C)).mp h2
  · rintro ⟨h1, h2⟩
    refine ⟨(connChipCopy_isWellLinked_iff hE hei hvi hinc hC).mpr h1, ?_⟩
    rw [connChipCopy_compl_image hE hei hC] at h2
    exact (connChipCopy_isWellLinked_iff hE hei hvi hinc (K.compl_subset C)).mpr h2

lemma connChipCopy_isInternallyConnected_iff {K : HGraph V E} {G : HGraph W F}
    {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {C : Finset E} (hC : C ⊆ K.edges) :
    K.IsInternallyConnected C ↔ G.IsInternallyConnected (C.image em) := by
  classical
  have hbd_sub : ∀ {A : Finset E}, A ⊆ C →
      (K.bd A ⊆ K.bd C ↔ G.bd (A.image em) ⊆ G.bd (C.image em)) := by
    intro A hA
    have h1 := connChipCopy_bd_image hE hei hvi hinc (hA.trans hC)
    have h2 := connChipCopy_bd_image hE hei hvi hinc hC
    rw [h1, h2]
    constructor
    · exact Finset.image_subset_image
    · intro hsub v hv
      have hvm : vm v ∈ (K.bd C).image vm := hsub (Finset.mem_image_of_mem vm hv)
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hvm
      have := hvi (K.bd_subset_verts C hw) (K.bd_subset_verts A hv) heq
      rwa [← this]
  constructor
  · rintro ⟨hne, hic⟩
    refine ⟨hne.image em, fun B₁ B₂ hu hdisj hne1 hne2 ⟨hb1, hb2⟩ => ?_⟩
    let A₁ := C.filter (fun e => em e ∈ B₁)
    let A₂ := C.filter (fun e => em e ∈ B₂)
    have hA₁ : A₁ ⊆ C := Finset.filter_subset _ _
    have hA₂ : A₂ ⊆ C := Finset.filter_subset _ _
    have hA₁_img : A₁.image em = B₁ := by
      ext f; simp only [A₁, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, h⟩, heq⟩ => heq ▸ h, fun hf => by
        obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_left B₂ hf)
        exact ⟨e, ⟨heC, hf⟩, rfl⟩⟩
    have hA₂_img : A₂.image em = B₂ := by
      ext f; simp only [A₂, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, h⟩, heq⟩ => heq ▸ h, fun hf => by
        obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_right B₁ hf)
        exact ⟨e, ⟨heC, hf⟩, rfl⟩⟩
    have hAu : A₁ ∪ A₂ = C := by
      apply Finset.Subset.antisymm (Finset.union_subset hA₁ hA₂)
      intro e heC
      rcases Finset.mem_union.mp (hu.symm ▸ Finset.mem_image_of_mem em heC) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heC, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heC, h2⟩)
    have hAdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun e h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hneA₁ : A₁.Nonempty := by
      obtain ⟨f, hf⟩ := hne1
      obtain ⟨e, he, _⟩ := Finset.mem_image.mp (hA₁_img.symm ▸ hf)
      exact ⟨e, he⟩
    have hneA₂ : A₂.Nonempty := by
      obtain ⟨f, hf⟩ := hne2
      obtain ⟨e, he, _⟩ := Finset.mem_image.mp (hA₂_img.symm ▸ hf)
      exact ⟨e, he⟩
    exact hic A₁ A₂ hAu hAdisj hneA₁ hneA₂
      ⟨(hbd_sub hA₁).mpr (hA₁_img.symm ▸ hb1), (hbd_sub hA₂).mpr (hA₂_img.symm ▸ hb2)⟩
  · rintro ⟨hne, hic⟩
    refine ⟨Finset.image_nonempty.mp hne, fun A₁ A₂ hu hdisj hne1 hne2 ⟨hb1, hb2⟩ => ?_⟩
    have hA₁ : A₁ ⊆ C := hu ▸ Finset.subset_union_left
    have hA₂ : A₂ ⊆ C := hu ▸ Finset.subset_union_right
    have hBdisj : Disjoint (A₁.image em) (A₂.image em) := Finset.disjoint_left.mpr fun f h1 h2 => by
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hdisj ha₁ ((hei (hC (hA₂ ha₂)) (hC (hA₁ ha₁)) heq) ▸ ha₂)
    exact hic (A₁.image em) (A₂.image em) (by rw [← Finset.image_union, hu]) hBdisj
      (hne1.image em) (hne2.image em) ⟨(hbd_sub hA₁).mp hb1, (hbd_sub hA₂).mp hb2⟩

/-- Connchips are preserved and reflected by any bijective edge map and injective incidence-preserving
vertex map between hypergraphs. -/
theorem connChipCopy_isConnChip_iff {K : HGraph V E} {G : HGraph W F}
    {em : E → F} {vm : V → W}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    {s k : ℕ} {C : Finset E} (hC : C ⊆ K.edges) :
    K.IsConnChip s k C ↔ G.IsConnChip s k (C.image em) := by
  have hsubG : C.image em ⊆ G.edges := hE ▸ Finset.image_subset_image hC
  have hlam := connChipCopy_lam_image hE hei hvi hinc hC
  have hcardC : (C.image em).card = C.card := Finset.card_image_of_injOn (hei.mono hC)
  have hcompl := connChipCopy_compl_image hE hei hC
  have hcardCc : (G.compl (C.image em)).card = (K.compl C).card := by
    rw [hcompl]; exact Finset.card_image_of_injOn (hei.mono (K.compl_subset C))
  have hcardV : (G.edgeVerts (C.image em)).card = (K.edgeVerts C).card := by
    rw [connChipCopy_edgeVerts_image hinc hC]
    exact Finset.card_image_of_injOn (hvi.mono (K.edgeVerts_subset_verts hC))
  have hic := connChipCopy_isInternallyConnected_iff hE hei hvi hinc hC
  have hdwl := connChipCopy_isDoublyWellLinked_iff hE hei hvi hinc hC
  unfold HGraph.IsConnChip
  rw [hlam, hcardC, hcardCc, hcardV, hic, hdwl]
  exact ⟨fun h => ⟨hsubG, h.2⟩, fun h => ⟨hC, h.2⟩⟩

end Relabel

/-! ## Bridging local stores and `S.torsoHGraph t` -/

/-- `S.vGlob` is injective on `(S.torsoHGraph t).verts`. -/
lemma SBDState.Valid.vGlob_injOn_torsoHGraph {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_int : S.nIsLeaf.getD t 0 = 0) :
    Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph t).verts := by
  let tN : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  have hdeg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt
    have hl := (hV.leaf_flag tN).1.mpr (by wr_omega)
    change S.nIsLeaf.getD t 0 = 1 at hl; wr_omega
  intro a ha b hb hab
  rw [SBDState.torsoHGraph_verts] at ha hb
  exact hV.arena_vGlob_inj tN hdeg a ha b hb hab

/-- Relabeling invariance between a local store `K` (with forward map `F` and vertex map `vm`) and
`S.torsoHGraph t`, obtained by lifting both to the global-vertex image under `S.vGlob`. -/
lemma connChipLocal_torsoHGraph_bridge {G K : HGraph ℕ ℕ} {S : SBDState}
    (hV : S.Valid G) {t s k : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_int : S.nIsLeaf.getD t 0 = 0) {em vm : ℕ → ℕ}
    (hEdges : K.edges.image em = S.torsoEdgeSet t)
    (hEdgeInj : Set.InjOn em K.edges) (hVertexInj : Set.InjOn vm K.verts)
    (hInc : ∀ e ∈ K.edges, (K.inc e).image vm =
      (S.hg.toHGraph.inc (em e)).image (fun v => S.vGlob.getD v 0)) :
    let Ht : HGraph ℕ ℕ :=
      { edges := S.torsoEdgeSet t
        inc := fun e => if e ∈ S.torsoEdgeSet t then (S.hg.toHGraph.inc e).image (fun v => S.vGlob.getD v 0) else ∅ }
    (∀ C ⊆ K.edges, K.IsConnChip s k C ↔ Ht.IsConnChip s k (C.image em)) ∧
    (∀ C ⊆ (S.torsoHGraph t).edges, (S.torsoHGraph t).IsConnChip s k C ↔ Ht.IsConnChip s k C) ∧
    (∀ C ⊆ K.edges, K.IsDoublyWellLinked C ↔ (S.torsoHGraph t).IsDoublyWellLinked (C.image em)) ∧
    (∀ C ⊆ K.edges, K.lam C = (S.torsoHGraph t).lam (C.image em)) := by
  intro Ht
  have h1 : ∀ e ∈ K.edges, (K.inc e).image vm = Ht.inc (em e) := by
    intro e he
    have he' : em e ∈ S.torsoEdgeSet t := hEdges ▸ Finset.mem_image_of_mem em he
    simp only [Ht, ite_eq_left he']
    exact hInc e he
  have h2E : (S.torsoHGraph t).edges.image id = Ht.edges := by simp [SBDState.torsoHGraph, Ht]
  have h2I : Set.InjOn (id : ℕ → ℕ) (S.torsoHGraph t).edges := fun _ _ _ _ h => h
  have h2V : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph t).verts :=
    hV.vGlob_injOn_torsoHGraph ht_cap ht_act ht_int
  have h2inc : ∀ e ∈ (S.torsoHGraph t).edges,
      ((S.torsoHGraph t).inc e).image (fun v => S.vGlob.getD v 0) = Ht.inc (id e) := by
    intro e he
    have he' : e ∈ S.torsoEdgeSet t := he
    simp only [SBDState.torsoHGraph, Ht, id, ite_eq_left he']
  refine ⟨fun C hC => connChipCopy_isConnChip_iff hEdges hEdgeInj hVertexInj h1 hC,
    fun C hC => by simpa only [Finset.image_id] using connChipCopy_isConnChip_iff h2E h2I h2V h2inc hC,
    fun C hC => ?_, fun C hC => ?_⟩
  · have hC' : C.image em ⊆ (S.torsoHGraph t).edges := by
      change C.image em ⊆ S.torsoEdgeSet t; rw [← hEdges]; exact Finset.image_subset_image hC
    rw [connChipCopy_isDoublyWellLinked_iff hEdges hEdgeInj hVertexInj h1 hC,
      ← Finset.image_id (s := C.image em),
      ← connChipCopy_isDoublyWellLinked_iff h2E h2I h2V h2inc hC', Finset.image_id]
  · have hC' : C.image em ⊆ (S.torsoHGraph t).edges := by
      change C.image em ⊆ S.torsoEdgeSet t; rw [← hEdges]; exact Finset.image_subset_image hC
    rw [← connChipCopy_lam_image hEdges hEdgeInj hVertexInj h1 hC,
      ← Finset.image_id (s := C.image em),
      connChipCopy_lam_image h2E h2I h2V h2inc hC', Finset.image_id]

/-! ## Queue coverage preservation across a chipping split -/

/-- **Queue coverage preservation across a split (Lemma 11.4, Claim 2 + Lemma 11.3):**
Splitting internal node `t` along a doubly well-linked chip `C_ar` and appending `(t, pArena)` and
`(tC, e)` for all `e ∈ mapOut.take C_ar.length ++ [cArena]` preserves `S.ConnChipQueueCovered s k Q`. -/
theorem SBDState.ConnChipQueueCovered.split_update {G : HGraph ℕ ℕ} {S S' : SBDState}
    {s k t : ℕ} {C_ar mapOut : List ℕ} {Q : List (ℕ × ℕ)}
    (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C_ar mapOut)
    (hV' : S'.Valid G)
    (hLen : C_ar.length ≤ mapOut.length)
    (hC_dwl : (S.torsoHGraph t).IsDoublyWellLinked C_ar.toFinset)
    (hQ : S.ConnChipQueueCovered s k Q) :
    let pArena := S'.hTorsoE.getD (2 * S.teNext) 0
    let cArena := S'.hTorsoE.getD (2 * S.teNext + 1) 0
    let tC := S.nodeNext
    let childEdges := mapOut.take C_ar.length ++ [cArena]
    S'.ConnChipQueueCovered s k (Q ++ [(t, pArena)] ++ childEdges.map (fun e => (tC, e))) := by
  classical
  dsimp only
  wr_set pArena := S'.hTorsoE.getD (2 * S.teNext) 0
  wr_set cArena := S'.hTorsoE.getD (2 * S.teNext + 1) 0
  wr_set tC := S.nodeNext
  wr_set childEdges := mapOut.take C_ar.length ++ [cArena]
  have hV := hVA.1
  intro u hu ha hi D hD
  by_cases huC : u = tC
  · -- New child torso `tC`: every edge of `S'.torsoEdgeSet tC` is enqueued in `childEdges`!
    subst huC
    obtain ⟨e, heD⟩ := Finset.card_pos.mp (show 0 < D.card by have := hD.2.2.1; wr_omega)
    have heT : e ∈ S'.torsoEdgeSet tC := hD.1 heD
    rw [connChipSplit_child_edges hV hSp hLen] at heT
    have he_mem : e ∈ childEdges := by
      rcases Finset.mem_insert.mp heT with rfl | hmem
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (List.mem_toFinset.mp hmem)
    exact ⟨e, heD, List.mem_append_right _ (List.mem_map.mpr ⟨e, he_mem, rfl⟩)⟩
  · have hu_old : u < S.nodeNext := by rw [hSp.nodeNext_eq] at hu; wr_omega
    have hu_cap : u < S.capN := lt_of_lt_of_le hu_old hV.nodeNext_le
    have ha_old : S.nActive.getD u 0 = 1 := by rwa [hSp.nActive_other u huC] at ha
    have hi_old : S.nIsLeaf.getD u 0 = 0 := by rwa [hSp.nIsLeaf_other u huC] at hi
    by_cases hut : u = t
    · -- Remaining parent torso `t`: if `pArena ∈ D`, witness `(t, pArena)`; else apply Lemma 11.3!
      subst u
      by_cases hp : pArena ∈ D
      · exact ⟨pArena, hp, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · -- Relate `S'.torsoHGraph t` to `(S.torsoHGraph t).contractSet C_ar.toFinset` via `em`.
        let G0 := S.torsoHGraph t
        let G1 := S'.torsoHGraph t
        let A := C_ar.toFinset
        have hA_sub : A ⊆ G0.edges := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
        have hA_ne : A.Nonempty := by
          have := hSp.C_ge2
          rcases hC : C_ar with _ | ⟨a, _⟩
          · simp [hC] at this
          · exact ⟨a, List.mem_toFinset.mpr (by simp [hC])⟩
        let em : ℕ → Option ℕ := fun e => if e = pArena then none else some e
        have hp_not_old : ∀ e ∈ S.torsoEdgeSet t \ A, e ≠ pArena := fun e he heq => by
          have he' := Finset.mem_sdiff.mp he
          have := (connChipSplit_boundary_ne_survivor hV hSp he'.1
            (fun hm => he'.2 (List.mem_toFinset.mpr hm))).1
          exact this heq.symm
        have hG1_edges : G1.edges = insert pArena (G0.edges \ A) :=
          connChipSplit_parent_edges hSp
        have hIm : G1.edges.image em = (G0.contractSet A).edges := by
          rw [hG1_edges, Finset.image_insert]
          have h1 : (G0.edges \ A).image em = (G0.edges \ A).image some :=
            Finset.image_congr fun e he => ite_eq_right (hp_not_old e he)
          rw [h1]; simp only [em, ite_eq_left rfl, HGraph.contractSet]
        have hInj : Set.InjOn em G1.edges := by
          intro a ha b hb heq
          by_cases ha' : a = pArena <;> by_cases hb' : b = pArena <;> simp_all [em]
        -- Lift both `G1` and `G0.contractSet A` through `S.vGlob` (which agrees with `S'.vGlob` on old verts).
        let Gc := G0.contractSet A
        let GcGlob : HGraph ℕ (Option ℕ) :=
          { edges := Gc.edges
            inc := fun x => if x ∈ Gc.edges then (Gc.inc x).image (fun v => S.vGlob.getD v 0) else ∅ }
        have hv1 : Set.InjOn (fun v => S'.vGlob.getD v 0) G1.verts :=
          hV'.vGlob_injOn_torsoHGraph (hSp.capN_eq ▸ hSp.t_lt) ha hi
        have hv0 : Set.InjOn (fun v => S.vGlob.getD v 0) Gc.verts := by
          have hsub : Gc.verts ⊆ G0.verts := by
            intro v hv
            obtain ⟨x, hx, hvx⟩ := HGraph.mem_verts.mp hv
            cases x with
            | none => exact G0.bd_subset_verts A hvx
            | some e => exact G0.inc_subset_verts (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hx)).1 hvx
          exact (hV.vGlob_injOn_torsoHGraph hSp.t_lt hSp.t_act hSp.t_int).mono hsub
        have hInc1 : ∀ e ∈ G1.edges, (G1.inc e).image (fun v => S'.vGlob.getD v 0) = GcGlob.inc (em e) := by
          intro e he
          have he' : e ∈ S'.torsoEdgeSet t := he
          have hem_in : em e ∈ Gc.edges := hIm ▸ Finset.mem_image_of_mem em he
          simp only [GcGlob, ite_eq_left hem_in, G1, SBDState.torsoHGraph, ite_eq_left he']
          by_cases hep : e = pArena
          · subst hep
            simp only [em, ite_eq_left rfl, Gc, HGraph.contractSet]
            have hbd_eq : (S'.hg.toHGraph.inc pArena).image (fun v => S'.vGlob.getD v 0) =
                (S.hg.toHGraph.bd A).image (fun v => S.vGlob.getD v 0) :=
              (connChipSplit_boundary_incidence hSp).1
            have hbd_G0 : (G0.bd A).image (fun v => S.vGlob.getD v 0) =
                (S.hg.toHGraph.bd A).image (fun v => S.vGlob.getD v 0) := by
              let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
              have ht_deg : 2 ≤ S.activeTree.degree tN := by
                by_contra hlt
                have hl := (hV.leaf_flag tN).1.mpr (by wr_omega)
                have := hSp.t_int; dsimp only [tN] at hl; wr_omega
              have hG0_maps := connChipLocal_boundary_image hVA ht_deg
                (K := G0) (em := id) (vm := fun v => S.vGlob.getD v 0)
                (by simp [G0, SBDState.torsoHGraph, tN]) (fun _ _ _ _ h => h)
                (hV.vGlob_injOn_torsoHGraph hSp.t_lt hSp.t_act hSp.t_int)
                (fun e' he' => by
                  have he'' : e' ∈ S.torsoEdgeSet t := he'
                  simp only [G0, SBDState.torsoHGraph, id, ite_eq_left he'']) hA_sub
              simpa only [Finset.image_id] using hG0_maps
            rw [hbd_eq, ← hbd_G0]
          · have he_surv : e ∈ G0.edges \ A := by
              rw [hG1_edges] at he; exact (Finset.mem_insert.mp he).resolve_left hep
            have he_old : e ∈ S.torsoEdgeSet t := (Finset.mem_sdiff.mp he_surv).1
            have he_notC : e ∉ C_ar := fun hm => (Finset.mem_sdiff.mp he_surv).2 (List.mem_toFinset.mpr hm)
            simp only [em, ite_eq_right hep, Gc, HGraph.contractSet, G0, SBDState.torsoHGraph,
              ite_eq_left he_old]
            exact connChipSplit_parent_incidence hV hSp he_old he_notC
        have hInc0 : ∀ x ∈ Gc.edges, (Gc.inc x).image (fun v => S.vGlob.getD v 0) = GcGlob.inc (id x) := by
          intro x hx; simp only [GcGlob, id, ite_eq_left hx]
        have hIm' : G1.edges.image em = GcGlob.edges := hIm
        have hD_GcGlob : GcGlob.IsConnChip s k (D.image em) :=
          (connChipCopy_isConnChip_iff hIm' hInj hv1 hInc1 hD.1).mp hD
        have hD_Gc : Gc.IsConnChip s k (D.image em) := by
          have hsub : D.image em ⊆ Gc.edges := hIm ▸ Finset.image_subset_image hD.1
          have h2E : Gc.edges.image id = GcGlob.edges := by simp [GcGlob]
          exact (connChipCopy_isConnChip_iff h2E (fun _ _ _ _ h => h) hv0 hInc0 hsub).mpr
            (by rwa [Finset.image_id])
        have hnone_not : none ∉ D.image em := by
          intro hm
          obtain ⟨e, heD, heq⟩ := Finset.mem_image.mp hm
          by_cases hep : e = pArena
          · exact hp (hep ▸ heD)
          · simp [em, ite_eq_right hep] at heq
        have hExp := HGraph.isConnChip_of_contractSet hA_sub hA_ne hC_dwl hD_Gc hnone_not
        obtain ⟨e, heExp, heQ⟩ := hQ t hu_old hSp.t_act hSp.t_int _ hExp
        rcases HGraph.mem_expandSet.mp heExp with ⟨hnone, _⟩ | hsome
        · exact (hnone_not hnone).elim
        · obtain ⟨e', he'D, heq⟩ := Finset.mem_image.mp hsome
          by_cases hep : e' = pArena
          · exact (hp (hep ▸ he'D)).elim
          · simp only [em, ite_eq_right hep, Option.some.injEq] at heq
            exact ⟨e, heq ▸ he'D, List.mem_append_left _ (List.mem_append_left _ heQ)⟩
    · -- Untouched active internal node `u ∉ {t, tC}`: isomorphic torso via `connChipSplit_other_labels`!
      have hOther := connChipSplit_other_labels (parentLocal := 0) (R := []) hV hSp hLen hu_cap ha_old hi_old hut
      let Ht : HGraph ℕ ℕ :=
        { edges := S.torsoEdgeSet u
          inc := fun e => if e ∈ S.torsoEdgeSet u then (S.hg.toHGraph.inc e).image (fun v => S.vGlob.getD v 0) else ∅ }
      have hv' : Set.InjOn (fun v => S'.vGlob.getD v 0) (S'.torsoHGraph u).verts :=
        hV'.vGlob_injOn_torsoHGraph (hSp.capN_eq ▸ hu_cap) ha hi
      have hv0 : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph u).verts :=
        hV.vGlob_injOn_torsoHGraph hu_cap ha_old hi_old
      have hInc' : ∀ e ∈ (S'.torsoHGraph u).edges,
          ((S'.torsoHGraph u).inc e).image (fun v => S'.vGlob.getD v 0) = Ht.inc (id e) := by
        intro e he
        have he' : e ∈ S'.torsoEdgeSet u := he
        have heS : e ∈ S.torsoEdgeSet u := hOther.1 ▸ he'
        simp only [SBDState.torsoHGraph, Ht, id, ite_eq_left he', ite_eq_left heS]
        exact hOther.2.1 e heS
      have hInc0 : ∀ e ∈ (S.torsoHGraph u).edges,
          ((S.torsoHGraph u).inc e).image (fun v => S.vGlob.getD v 0) = Ht.inc (id e) := by
        intro e he
        have he' : e ∈ S.torsoEdgeSet u := he
        simp only [SBDState.torsoHGraph, Ht, id, ite_eq_left he']
      have hE' : (S'.torsoHGraph u).edges.image id = Ht.edges := by
        simp [SBDState.torsoHGraph, Ht, hOther.1]
      have hE0 : (S.torsoHGraph u).edges.image id = Ht.edges := by
        simp [SBDState.torsoHGraph, Ht]
      have hD_Ht : Ht.IsConnChip s k D := by
        have h := (connChipCopy_isConnChip_iff hE' (fun _ _ _ _ h => h) hv' hInc' hD.1).mp hD
        rwa [Finset.image_id] at h
      have hD_old : (S.torsoHGraph u).IsConnChip s k D := by
        have hDsub : D ⊆ (S.torsoHGraph u).edges := by
          change D ⊆ S.torsoEdgeSet u; rw [← hOther.1]; exact hD.1
        exact (connChipCopy_isConnChip_iff hE0 (fun _ _ _ _ h => h) hv0 hInc0 hDsub).mpr
          (by rwa [Finset.image_id])
      obtain ⟨e, heD, heQ⟩ := hQ u hu_old ha_old hi_old D hD_old
      exact ⟨e, heD, List.mem_append_left _ (List.mem_append_left _ heQ)⟩

/-! ## Claim 1 of Lemma 11.4: all internal separations stay doubly well-linked and bounded -/

/-- Every internal separation of `S` has adhesion size `≤ r` and is doubly well-linked in `G`. -/
def SBDState.AllIntSepDWL (G : HGraph ℕ ℕ) (S : SBDState) (hV : S.Valid G) (r : ℕ) : Prop :=
  ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
    2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
    (hV.toSBD.adh x y).card ≤ r ∧ G.IsDoublyWellLinked (hV.toSBD.edgeSide x y)

/-- A singleton hyperedge set `{e}` is always well-linked. -/
lemma HGraph.isWellLinked_singleton {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : HGraph V E) (e : E) : G.IsWellLinked {e} := by
  intro B₁ B₂ hu _
  have he : e ∈ B₁ ∪ B₂ := hu.symm ▸ Finset.mem_singleton_self e
  rcases Finset.mem_union.mp he with h1 | h2
  · left
    have hsub : B₁ ⊆ {e} := hu ▸ Finset.subset_union_left
    have heq : B₁ = {e} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h1)
    rw [heq]
  · right
    have hsub : B₂ ⊆ {e} := hu ▸ Finset.subset_union_right
    have heq : B₂ = {e} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2)
    rw [heq]

/-- **Claim 1 of Lemma 11.4 across a split**: `AllIntSepDWL` is preserved across `IsSplitState`
whenever the split chip `C_ar` is doubly well-linked in `S.torsoHGraph t` and has boundary size
at most `r`. -/
theorem SBDState.AllIntSepDWL.split {G : HGraph ℕ ℕ} {S S' : SBDState}
    {t r : ℕ} {C_ar mapOut : List ℕ}
    (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C_ar mapOut)
    (hV' : S'.Valid G)
    (hDWL : S.AllIntSepDWL G hVA.1 r)
    (hC_dwl : (S.torsoHGraph t).IsDoublyWellLinked C_ar.toFinset)
    (hC_lam : (S.torsoHGraph t).lam C_ar.toFinset ≤ r) :
    S'.AllIntSepDWL G hV' r := by
  classical
  obtain ⟨hV'', tCN', tN', π, htC, htN, hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hv_eq : hV' = hV'' := Subsingleton.elim _ _
  subst hv_eq
  wr_set hV := hVA.1
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht_deg : 2 ≤ S.activeTree.degree tN := hSO.deg_t
  wr_set f := arenaEdgeNbr hV tN ht_deg
  wr_set C_nbrs := C_ar.toFinset.image f
  have hC_sub : C_ar.toFinset ⊆ S.torsoEdgeSet t := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
  -- Translate `hC_dwl` and `hC_lam` from `S.torsoHGraph t` to `hV.toSBD.torso tN`.
  have hE_t : (S.torsoHGraph t).edges.image f = (hV.toSBD.torso tN).edges :=
    arenaEdgeNbr_image_all hV ht_deg
  have hInj_t : Set.InjOn f (S.torsoHGraph t).edges := arenaEdgeNbr_injOn hV ht_deg
  have hV_t : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph t).verts :=
    hV.vGlob_injOn_torsoHGraph hSp.t_lt hSp.t_act hSp.t_int
  have hInc_t : ∀ e ∈ (S.torsoHGraph t).edges,
      ((S.torsoHGraph t).inc e).image (fun v => S.vGlob.getD v 0) = (hV.toSBD.torso tN).inc (f e) := by
    intro e he
    have he' : e ∈ S.torsoEdgeSet t := he
    simp only [SBDState.torsoHGraph, ite_eq_left he']
    exact arena_inc_image_eq_adh hVA ht_deg he'
  have hCnbrs_dwl : (hV.toSBD.torso tN).IsDoublyWellLinked C_nbrs :=
    (connChipCopy_isDoublyWellLinked_iff hE_t hInj_t hV_t hInc_t hC_sub).mp hC_dwl
  have hCnbrs_lam : (hV.toSBD.torso tN).lam C_nbrs ≤ r := by
    have hlam := connChipCopy_lam_image hE_t hInj_t hV_t hInc_t hC_sub
    exact hlam.le.trans hC_lam
  -- Every neighbor `u` of `tN` has `G.IsWellLinked (hV.toSBD.edgeSide u tN)` (internal by `hDWL`, leaf by singleton!).
  have hnbr_wl : ∀ u ∈ hV.toSBD.tree.neighborFinset tN, G.IsWellLinked (hV.toSBD.edgeSide u tN) := by
    intro u hu
    have hadj : S.activeTree.Adj tN u := (SimpleGraph.mem_neighborFinset ..).mp hu
    by_cases hdegU : 2 ≤ S.activeTree.degree u
    · exact (hDWL u tN hadj.symm hdegU ht_deg).2.1
    · have hlf : hV.toSBD.tree.degree u ≤ 1 := by
        convert (show S.activeTree.degree u ≤ 1 by wr_omega) using 1
        exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree u) (Subsingleton.elim _ _)
      rw [hV.toSBD.edgeSide_leaf hlf hadj.symm]
      exact G.isWellLinked_singleton _
  have hCnbrs_sub : C_nbrs ⊆ (hV.toSBD.torso tN).edges := hE_t ▸ Finset.image_subset_image hC_sub
  have hNew_dwl : G.IsDoublyWellLinked (hV'.toSBD.edgeSide tCN' tN') := by
    have heq : hV'.toSBD.edgeSide tCN' tN' = hV.toSBD.expandTorso tN C_nbrs := by
      have h1 := SuperbranchDecomp.isSplitOf_edgeSide_new hSO
      have h2 : C_nbrs ∩ hV.toSBD.tree.neighborFinset tN = C_nbrs :=
        Finset.inter_eq_left.mpr hCnbrs_sub
      exact h1.trans (congrArg (fun X => X.biUnion (fun s => hV.toSBD.edgeSide s tN)) h2.symm)
    rw [heq]
    refine ⟨SuperbranchDecomp.expandTorso_isWellLinked_of_mem hV.toSBD ht_deg hCnbrs_sub
        (fun u hu => hnbr_wl u (hCnbrs_sub hu)) hCnbrs_dwl.1, ?_⟩
    rw [← hV.toSBD.expandTorso_compl ht_deg hCnbrs_sub]
    exact SuperbranchDecomp.expandTorso_isWellLinked_of_mem hV.toSBD ht_deg
      ((hV.toSBD.torso tN).compl_subset C_nbrs)
      (fun u hu => hnbr_wl u ((hV.toSBD.torso tN).compl_subset C_nbrs hu)) hCnbrs_dwl.2
  intro x y hxy hx hy
  by_cases hpi : π x = π y
  · -- The new edge `(tCN', tN')` or `(tN', tCN')`!
    rcases hSO.contracted.map_inj_outside x y hpi with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hxy.ne rfl).elim
    · refine ⟨by rw [hSO.adh_new]; exact hCnbrs_lam, hNew_dwl⟩
    · have hadh_symm : hV'.toSBD.adh x y = hV'.toSBD.adh y x :=
        hV'.toSBD.adh_symm (s := y) (t := x) hxy.symm
      have hside_symm : hV'.toSBD.edgeSide x y = G.compl (hV'.toSBD.edgeSide y x) :=
        hV'.toSBD.edgeSide_symm (s := y) (t := x) hxy.symm
      refine ⟨by rw [hadh_symm, hSO.adh_new]; exact hCnbrs_lam, ?_⟩
      rw [hside_symm]
      refine ⟨hNew_dwl.2, ?_⟩
      have hsub := hV'.toSBD.edgeSide_subset y x
      rw [G.compl_compl hsub]
      exact hNew_dwl.1
  · -- An old edge `(x, y)` with `π x ≠ π y`: adhesion and edgeSide are preserved!
    have hadj_old : S.activeTree.Adj (π x) (π y) :=
      (hSO.contracted.adj_iff x y).mpr (Or.inl ⟨hxy, fun h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hpi (by rw [hSO.contracted.map_u, hSO.contracted.map_v])⟩)
    have hdeg_pi : ∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z → 2 ≤ S.activeTree.degree (π z) := by
      intro z hz
      by_cases hzC : z = tCN'
      · rw [hzC, hSO.contracted.map_u]; exact ht_deg
      by_cases hzR : z = tN'
      · rw [hzR, hSO.contracted.map_v]; exact ht_deg
      have hz_ne_nN : z.1 ≠ S.nodeNext := fun h => hzC (Subtype.ext (h.trans htC.symm))
      have hpi_val : (π z).1 = z.1 := by rw [hπ z, ite_eq_right hz_ne_nN]
      have hnl' : S'.nIsLeaf.getD z.1 0 = 0 := by
        have hne1 : S'.nIsLeaf.getD z.1 0 ≠ 1 := fun h => by
          have := (hV'.leaf_flag z).1.mp h; wr_omega
        rcases (hV'.leaf_flag z).2 with h | h <;> wr_omega
      have hnl : S.nIsLeaf.getD (π z).1 0 = 0 := by
        rw [hpi_val, ← hSp.nIsLeaf_other z.1 hz_ne_nN]; exact hnl'
      by_contra hlt
      have := (hV.leaf_flag (π z)).1.mpr (by wr_omega)
      wr_omega
    have hold := hDWL (π x) (π y) hadj_old (hdeg_pi x hx) (hdeg_pi y hy)
    have hadh_eq : hV'.toSBD.adh x y = hV.toSBD.adh (π x) (π y) :=
      (hSO.contracted.adh_eq x y hxy hpi).symm
    have hside_eq : hV'.toSBD.edgeSide x y = hV.toSBD.edgeSide (π x) (π y) :=
      SuperbranchDecomp.isSplitOf_edgeSide_eq hSO hxy hpi
    rw [hadh_eq, hside_eq]
    exact hold

/-- In any valid superbranch decomposition `S` of `G`, the number of active internal nodes is at most
`G.edges.card` (and in fact `≤ G.edges.card - 2` when `|E(G)| ≥ 3`). -/
theorem SBDState.Valid.intCount_le_edges {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) :
    hV.toSBD.internals.card ≤ G.edges.card := by
  classical
  have hd := hV.toSBD.sum_degree_internals_le
  have h3 : 3 * hV.toSBD.internals.card ≤ ∑ x ∈ hV.toSBD.internals, hV.toSBD.tree.degree x := by
    calc 3 * hV.toSBD.internals.card = ∑ _x ∈ hV.toSBD.internals, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ hV.toSBD.internals, hV.toSBD.tree.degree x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx2 : 2 ≤ hV.toSBD.tree.degree x := (Finset.mem_filter.mp hx).2
        rcases hV.supercubic x with h1 | h3
        · exfalso
          have h1' : hV.toSBD.tree.degree x ≤ 1 := by
            convert h1 using 1
            exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree x) (Subsingleton.elim _ _)
          wr_omega
        · convert h3 using 1
          exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree x) (Subsingleton.elim _ _)
  wr_omega

end MinorDecomp
