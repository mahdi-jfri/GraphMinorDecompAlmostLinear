module

public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Torsos in the arena (for Section 9)

A stored superbranch decomposition keeps the torsos of its internal nodes in one hypergraph, the
arena `S.hg`, as disjoint pieces. The arena hyperedge of the half-edge `h` of `t` stands for the
neighbour of `t` across `h` (`arenaEdgeNbr`), and its vertices are the adhesion of that edge.
Lemma 9.9 runs Lemma 9.6 on the arena hyperedges of a torso. This file moves its results from
the arena to the torso:

* a set of arena hyperedges of `torso(t)` that is well-linked in the arena is well-linked in
  `torso(t)` (`arena_isWellLinked_torso`), because the order `λ` of each subset is the same in
  both (`arena_bd_image_eq_torso_bd`);
* each arena hyperedge of `torso(t)` has at most `adhsize(𝒯)` vertices (`arena_card_inc_le`);
* the arena hyperedges of `torso(t)` other than one have order at most `adhsize(𝒯)`
  (`arena_lam_sdiff_le`): their complement in `torso(t)` is one hyperedge.
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- A set of arena hyperedges of `torso(t)` that is well-linked in the arena is well-linked in
`torso(t)`, with its hyperedges named by the neighbours of `t`. -/
theorem arena_isWellLinked_torso (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1)
    (hwl : S.hg.toHGraph.IsWellLinked C) :
    (hVA.1.toSBD.torso tN).IsWellLinked (C.image (arenaEdgeNbr hVA.1 tN ht)) := by
  classical
  wr_set f := arenaEdgeNbr hVA.1 tN ht
  have hinj : Set.InjOn f (C : Set ℕ) :=
    (arenaEdgeNbr_injOn hVA.1 ht).mono (Finset.coe_subset.mpr hC)
  have hlam : ∀ B ⊆ C, S.hg.toHGraph.lam B = (hVA.1.toSBD.torso tN).lam (B.image f) :=
    fun B hB => (arena_bd_image_eq_torso_bd hVA ht (hB.trans hC)).2.2.2.1
  intro B₁' B₂' hU hD
  have hmemC : ∀ s ∈ B₁' ∪ B₂', ∃ e ∈ C, f e = s := fun s hs => by
    rw [hU] at hs; exact Finset.mem_image.mp hs
  have himg : ∀ B' : Finset _, B' ⊆ B₁' ∪ B₂' → (C.filter fun e => f e ∈ B').image f = B' := by
    intro B' hB'
    ext s
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
    · intro hs
      obtain ⟨e, he, rfl⟩ := hmemC s (hB' hs)
      exact ⟨e, ⟨he, hs⟩, rfl⟩
  have h1 := himg B₁' Finset.subset_union_left
  have h2 := himg B₂' Finset.subset_union_right
  have hU' : (C.filter fun e => f e ∈ B₁') ∪ (C.filter fun e => f e ∈ B₂') = C := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      have : f e ∈ B₁' ∪ B₂' := by rw [hU]; exact Finset.mem_image_of_mem f he
      rcases Finset.mem_union.mp this with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
  have hD' : Disjoint (C.filter fun e => f e ∈ B₁') (C.filter fun e => f e ∈ B₂') := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter] at he1 he2
    exact Finset.disjoint_left.mp hD he1.2 he2.2
  rcases hwl _ _ hU' hD' with h | h
  · left
    calc (hVA.1.toSBD.torso tN).lam (C.image f) = S.hg.toHGraph.lam C := (hlam C le_rfl).symm
      _ ≤ S.hg.toHGraph.lam (C.filter fun e => f e ∈ B₁') := h
      _ = (hVA.1.toSBD.torso tN).lam ((C.filter fun e => f e ∈ B₁').image f) :=
          hlam _ (Finset.filter_subset _ _)
      _ = (hVA.1.toSBD.torso tN).lam B₁' := congrArg _ h1
  · right
    calc (hVA.1.toSBD.torso tN).lam (C.image f) = S.hg.toHGraph.lam C := (hlam C le_rfl).symm
      _ ≤ S.hg.toHGraph.lam (C.filter fun e => f e ∈ B₂') := h
      _ = (hVA.1.toSBD.torso tN).lam ((C.filter fun e => f e ∈ B₂').image f) :=
          hlam _ (Finset.filter_subset _ _)
      _ = (hVA.1.toSBD.torso tN).lam B₂' := congrArg _ h2

/-- Each arena hyperedge of `torso(t)` has at most `adhsize(𝒯)` vertices. -/
theorem arena_card_inc_le (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    (S.hg.toHGraph.inc e).card ≤ hVA.1.toSBD.adhSize := by
  have himg := arena_inc_image_eq_adh hVA ht he
  have hsub : S.hg.toHGraph.inc e ⊆ S.torsoVertSet tN.1 := fun lv hlv =>
    HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩
  have hinj : Set.InjOn (fun lv => S.vGlob.getD lv 0) (S.hg.toHGraph.inc e : Set ℕ) :=
    fun a ha b hb hab => hVA.1.arena_vGlob_inj tN ht a (hsub ha) b (hsub hb) hab
  rw [← Finset.card_image_of_injOn hinj, himg]
  exact hVA.1.toSBD.card_adh_le_adhSize (arenaEdgeNbr_adj hVA.1 ht he).symm

/-- The arena hyperedges of `torso(t)` other than `e₀` have order at most `adhsize(𝒯)`: their
complement in `torso(t)` is the one hyperedge of `e₀`. -/
theorem arena_lam_sdiff_le (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {e₀ : ℕ} (he₀ : e₀ ∈ S.torsoEdgeSet tN.1) :
    S.hg.toHGraph.lam (S.torsoEdgeSet tN.1 \ {e₀}) ≤ hVA.1.toSBD.adhSize := by
  classical
  wr_set f := arenaEdgeNbr hVA.1 tN ht
  have hsub : S.torsoEdgeSet tN.1 \ {e₀} ⊆ S.torsoEdgeSet tN.1 := Finset.sdiff_subset
  change (S.hg.toHGraph.bd _).card ≤ _
  rw [(arena_bd_image_eq_torso_bd hVA ht hsub).2.2.2.1]
  have himg : (S.torsoEdgeSet tN.1 \ {e₀}).image f =
      (hVA.1.toSBD.torso tN).compl {f e₀} := by
    have hall := arenaEdgeNbr_image_all hVA.1 ht
    have hinj := arenaEdgeNbr_injOn hVA.1 ht (tN := tN)
    rw [HGraph.compl]
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he', rfl⟩
      obtain ⟨he, hne⟩ := Finset.mem_sdiff.mp he'
      refine Finset.mem_sdiff.mpr ⟨?_, fun heq => hne
        (Finset.mem_singleton.mpr (hinj he he₀ (Finset.mem_singleton.mp heq)))⟩
      change f e ∈ S.activeTree.neighborFinset tN
      rw [← hall]; exact Finset.mem_image_of_mem f he
    · intro hs'
      obtain ⟨hs, hne⟩ := Finset.mem_sdiff.mp hs'
      change s ∈ S.activeTree.neighborFinset tN at hs
      rw [← hall] at hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hne ?_⟩, rfl⟩
      rw [Finset.mem_singleton.mp h]; exact Finset.mem_singleton_self _
  rw [himg, HGraph.lam_compl]
  calc (hVA.1.toSBD.torso tN).lam {f e₀}
      ≤ ((hVA.1.toSBD.torso tN).inc (f e₀)).card :=
        Finset.card_le_card (HGraph.bd_singleton_subset _ _)
    _ = (hVA.1.toSBD.adh (f e₀) tN).card := rfl
    _ ≤ hVA.1.toSBD.adhSize :=
        hVA.1.toSBD.card_adh_le_adhSize (arenaEdgeNbr_adj hVA.1 ht he₀).symm

end SBDState

end MinorDecomp
