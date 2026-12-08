module

public import MinorDecomp.Lean.TubrAlgoMath
public import MinorDecomp.Lean.SBDReplaceValid
public import MinorDecomp.Lean.SBDReplace
public import MinorDecomp.Lean.SBDSplitValid
public import MinorDecomp.Lean.SBDSplitFamily
public import MinorDecomp.Lean.DownWLSide
import MinorDecomp.Lean.SBDReplaceValidTree
import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Lean.UpWL
import MinorDecomp.Lean.WellLinked
import MinorDecomp.Wram.FastArithHook

/-!
# SBD store bridges for Section 13 (Korhonen, Lemmas 8.2, 8.3, 8.5, 8.6 and Main Lemma 4.7)

This file connects the concrete dynamic `SBDState` transitions (`IsSplitState`, `IsReplacedState`)
to the mathematical properties of `TubrAlgoMath.lean`:

* `SBDState.torsoHGraph_iso_toSBD_torso`: canonical `HGraphIso` between `S.torsoHGraph t` and
  `(hVA.valid.toSBD).torso tN`.
* `SuperbranchDecomp.expandTorso_isTriWellLinked_of_mem`: Lemma 6.5 lifted to `𝒯.expandTorso t C`.
* `isSplitState_torsos_and_seps`: across a single split `IsSplitState S S' t C mapOut`,
  - every internal torso of `S'` is isomorphic to an old torso `x ≠ t` of `S`, to
    `(S.torsoHGraph t).contractSet C.toFinset` (at `t`), or to
    `(S.torsoHGraph t).contractSet ((S.torsoHGraph t).compl C.toFinset)` (at `S.nodeNext`);
  - every internal separation of `S'` is either an old internal separation of `S` or
    `(C ▷ S, C̄ ▷ S)`, preserving order `< k` and doubly tri-well-linkedness.
* `isReplacedState_torsos_and_seps`: across a node replacement `IsReplacedState S St S' t nodeMap`,
  - every internal torso of `S'` is isomorphic to an old torso `u ≠ t` of `S` or to an internal
    torso of `St`;
  - every internal separation of `S'` is either an old internal separation of `S` or the expansion
    of an internal separation of `St`, preserving order `< k` and doubly well-linkedness.
-/

@[expose] public section

namespace MinorDecomp

open Finset HGraph

/-! ## Canonical isomorphism between `S.torsoHGraph t` and `hVA.valid.toSBD.torso tN` -/

theorem SBDState.torsoHGraph_iso_toSBD_torso {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) :
    HGraphIso (S.torsoHGraph tN.1) (hVA.valid.toSBD.torso tN)
      (fun lv => S.vGlob.getD lv 0) (arenaEdgeNbr hVA.valid tN ht) where
  injV := fun lv₁ h1 lv₂ h2 heq => by
    rw [S.torsoHGraph_verts tN.1] at h1 h2
    exact hVA.valid.arena_vGlob_inj tN ht lv₁ h1 lv₂ h2 heq
  injE := arenaEdgeNbr_injOn hVA.valid ht
  edges_eq := (arenaEdgeNbr_image_all hVA.valid ht).symm
  inc_eq := fun e he => by
    change (hVA.valid.toSBD).adh (arenaEdgeNbr hVA.valid tN ht e) tN =
      ((S.torsoHGraph tN.1).inc e).image (fun lv => S.vGlob.getD lv 0)
    rw [S.torsoHGraph_inc_of_mem he]
    exact (arena_inc_image_eq_adh hVA ht he).symm

/-! ## Lemma 6.5 lifted to `SuperbranchDecomp.expandTorso` -/

/-- If `C ⊆ E(torso(t))` is tri-well-linked in `torso(t)` and every `u ∈ C` has `ℒ(ut⃗)`
tri-well-linked in `G`, then `C ▷ 𝒯` is tri-well-linked in `G` (iterated Korhonen Lemma 6.5). -/
theorem SuperbranchDecomp.expandTorso_isTriWellLinked_of_mem {V E : Type*}
    [DecidableEq V] [DecidableEq E] {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) {C : Finset 𝒯.ι}
    (hC : C ⊆ (𝒯.torso t).edges)
    (htwl : ∀ u ∈ C, G.IsTriWellLinked (𝒯.edgeSide u t))
    (hCtwl : (𝒯.torso t).IsTriWellLinked C) :
    G.IsTriWellLinked (𝒯.expandTorso t C) := by
  classical
  rw [G.isTriWellLinked_iff_union]
  intro B₁ B₂ B₃ hu
  by_contra hlt
  rw [not_or, not_or, not_le, not_le, not_le] at hlt
  let isSplit (u : 𝒯.ι) (X : Finset E) : Prop :=
    (𝒯.edgeSide u t ∩ X).Nonempty ∧ (𝒯.edgeSide u t \ X).Nonempty
  let splitCnt (X₁ X₂ X₃ : Finset E) : ℕ :=
    (C.filter fun u => isSplit u X₁ ∨ isSplit u X₂ ∨ isSplit u X₃).card
  suffices ∀ m : ℕ, ∀ X₁ X₂ X₃ : Finset E,
      X₁ ∪ X₂ ∪ X₃ = 𝒯.expandTorso t C →
      G.lam X₁ < G.lam (𝒯.expandTorso t C) →
      G.lam X₂ < G.lam (𝒯.expandTorso t C) →
      G.lam X₃ < G.lam (𝒯.expandTorso t C) →
      splitCnt X₁ X₂ X₃ = m → False by
    exact this _ B₁ B₂ B₃ hu hlt.1 hlt.2.1 hlt.2.2 rfl
  have hexp_eq : 𝒯.expandTorso t C = C.biUnion fun u => 𝒯.edgeSide u t := by
    unfold SuperbranchDecomp.expandTorso
    congr 1; exact Finset.inter_eq_left.mpr hC
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro X₁ X₂ X₃ hU h1 h2 h3 hcnt
    by_cases hm0 : m = 0
    · -- Every `X_i` is a union of full `𝒯.edgeSide u t` (`u ∈ C`), so `X_i = 𝒯.expandTorso t D_i`.
      have hnosplit : ∀ u ∈ C, ∀ X ∈ ({X₁, X₂, X₃} : Finset (Finset E)), ¬ isSplit u X := by
        intro u huC X hX hsp
        have hpos : 0 < splitCnt X₁ X₂ X₃ := by
          refine card_pos.mpr ⟨u, mem_filter.mpr ⟨huC, ?_⟩⟩
          simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          · exact Or.inl hsp
          · exact Or.inr (Or.inl hsp)
          · exact Or.inr (Or.inr hsp)
        wr_omega
      have hX_eq : ∀ X : Finset E, X ∈ ({X₁, X₂, X₃} : Finset (Finset E)) →
          X ⊆ 𝒯.expandTorso t C →
          ∃ D ⊆ C, X = 𝒯.expandTorso t D := by
        intro X hXm hXC
        refine ⟨C.filter fun u => (𝒯.edgeSide u t ∩ X).Nonempty, filter_subset _ _, ?_⟩
        unfold SuperbranchDecomp.expandTorso
        have hsub : (C.filter fun u => (𝒯.edgeSide u t ∩ X).Nonempty) ∩ 𝒯.tree.neighborFinset t =
            C.filter fun u => (𝒯.edgeSide u t ∩ X).Nonempty :=
          Finset.inter_eq_left.mpr ((filter_subset _ _).trans hC)
        rw [hsub]
        ext e
        simp only [mem_biUnion, mem_filter]
        constructor
        · intro heX
          have heU := hXC heX
          rw [hexp_eq, mem_biUnion] at heU
          obtain ⟨u, huC, heu⟩ := heU
          exact ⟨u, ⟨huC, ⟨e, mem_inter.mpr ⟨heu, heX⟩⟩⟩, heu⟩
        · rintro ⟨u, ⟨huC, hne⟩, heu⟩
          by_contra henot
          exact hnosplit u huC X hXm ⟨hne, ⟨e, mem_sdiff.mpr ⟨heu, henot⟩⟩⟩
      obtain ⟨D₁, hD₁, hX₁⟩ := hX_eq X₁ (by simp) (hU ▸ subset_union_left.trans subset_union_left)
      obtain ⟨D₂, hD₂, hX₂⟩ := hX_eq X₂ (by simp) (hU ▸ subset_union_right.trans subset_union_left)
      obtain ⟨D₃, hD₃, hX₃⟩ := hX_eq X₃ (by simp) (hU ▸ subset_union_right)
      let D₁' := D₁ ∪ (C \ (D₁ ∪ D₂ ∪ D₃))
      have hD₁' : D₁' ⊆ C := union_subset hD₁ sdiff_subset
      have hmem_D : ∀ u ∈ C, ∀ e ∈ 𝒯.edgeSide u t, ∀ D ⊆ C, e ∈ 𝒯.expandTorso t D → u ∈ D := by
        intro u huC e heu D hDC heD
        unfold SuperbranchDecomp.expandTorso at heD
        obtain ⟨v, hv, hev⟩ := mem_biUnion.mp heD
        have hvD : v ∈ D := (mem_inter.mp hv).1
        by_cases huv : u = v
        · rwa [huv]
        · exact (Finset.disjoint_left.mp
            (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp (hC huC)) (𝒯.mem_nbr.mp (hC (hDC hvD))) huv)
            heu hev).elim
      have hX₁' : X₁ = 𝒯.expandTorso t D₁' := by
        rw [hX₁]
        ext e; simp only [SuperbranchDecomp.expandTorso, mem_biUnion, mem_inter]
        constructor
        · rintro ⟨u, ⟨hu, huN⟩, he⟩; exact ⟨u, ⟨mem_union_left _ hu, huN⟩, he⟩
        · rintro ⟨u, ⟨hu, huN⟩, he⟩
          rcases mem_union.mp hu with hu1 | huE
          · exact ⟨u, ⟨hu1, huN⟩, he⟩
          · exfalso
            have huC := (mem_sdiff.mp huE).1
            have huNot := (mem_sdiff.mp huE).2
            have heU : e ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hU, hexp_eq]; exact mem_biUnion.mpr ⟨u, huC, he⟩
            rcases mem_union.mp heU with h12 | h3'
            · rcases mem_union.mp h12 with h1' | h2'
              · exact huNot (mem_union_left _ (mem_union_left _ (hmem_D u huC e he D₁ hD₁ (hX₁ ▸ h1'))))
              · exact huNot (mem_union_left _ (mem_union_right _ (hmem_D u huC e he D₂ hD₂ (hX₂ ▸ h2'))))
            · exact huNot (mem_union_right _ (hmem_D u huC e he D₃ hD₃ (hX₃ ▸ h3')))
      have hDU : D₁' ∪ D₂ ∪ D₃ = C := by
        apply Subset.antisymm (union_subset (union_subset hD₁' hD₂) hD₃)
        intro u huC
        by_cases hm : u ∈ D₁ ∪ D₂ ∪ D₃
        · rcases mem_union.mp hm with h12 | h3'
          · rcases mem_union.mp h12 with h1' | h2'
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h1'))
            · exact mem_union_left _ (mem_union_right _ h2')
          · exact mem_union_right _ h3'
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨huC, hm⟩)))
      have htri := ((𝒯.torso t).isTriWellLinked_iff_union C).mp hCtwl D₁' D₂ D₃ hDU
      rw [𝒯.lam_torso ht hC, 𝒯.lam_torso ht (hD₁'.trans hC), 𝒯.lam_torso ht (hD₂.trans hC),
        𝒯.lam_torso ht (hD₃.trans hC), ← hX₁', ← hX₂, ← hX₃] at htri
      wr_omega
    · -- Pick a split `u ∈ C`, set `A = 𝒯.edgeSide u t`, and uncross `(X₁, X₂, X₃)` against `A`.
      have hpos : 0 < splitCnt X₁ X₂ X₃ := by wr_omega
      obtain ⟨u, huF⟩ := card_pos.mp hpos
      have huC : u ∈ C := (mem_filter.mp huF).1
      wr_set A := 𝒯.edgeSide u t
      have hAG : A ⊆ G.edges := 𝒯.edgeSide_subset u t
      have hAC : A ⊆ 𝒯.expandTorso t C := fun e he => by
        rw [hexp_eq]; exact mem_biUnion.mpr ⟨u, huC, he⟩
      have htwlA : G.IsTriWellLinked A := htwl u huC
      let upd (X : Finset E) : Finset E := if G.lam (A ∩ X) < G.lam A then X \ A else X ∪ A
      have hupd_lam : ∀ X, X ⊆ 𝒯.expandTorso t C → G.lam (upd X) ≤ G.lam X := by
        intro X hXC
        dsimp only [upd]
        split_ifs with hltA
        · have hwlA := htwlA.isWellLinked
          have hApart : (A ∩ X) ∪ (A ∩ G.compl X) = A := by
            ext e; simp only [mem_union, mem_inter, HGraph.mem_compl]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro heA; by_cases heX : e ∈ X
              · exact Or.inl ⟨heA, heX⟩
              · exact Or.inr ⟨heA, hAG heA, heX⟩
          have hAdisj : Disjoint (A ∩ X) (A ∩ G.compl X) := by
            rw [disjoint_left]; intro e ha hb
            exact (HGraph.mem_compl.mp (mem_inter.mp hb).2).2 (mem_inter.mp ha).2
          have hACc : G.lam A ≤ G.lam (A ∩ G.compl X) :=
            (hwlA _ _ hApart hAdisj).resolve_left (not_le.mpr hltA)
          have hsub := G.lam_submodular X (G.compl A)
          rw [G.lam_compl] at hsub
          have hcap : G.lam (X ∩ G.compl A) = G.lam (X \ A) := by
            rw [← G.lam_inter_edges (X \ A)]
            congr 1; ext e; simp only [HGraph.compl, mem_inter, mem_sdiff]; tauto
          have hcup : G.lam (X ∪ G.compl A) = G.lam (A ∩ G.compl X) := by
            rw [← G.lam_compl (X ∪ G.compl A)]
            congr 1; ext e
            simp only [HGraph.compl, mem_sdiff, mem_union, mem_inter]
            constructor
            · rintro ⟨heG, hnot⟩
              exact ⟨by by_contra h; exact hnot (Or.inr ⟨heG, h⟩), ⟨heG, fun h => hnot (Or.inl h)⟩⟩
            · rintro ⟨heA, ⟨heG, heX⟩⟩
              exact ⟨heG, fun h => h.elim heX (fun ⟨_, hn⟩ => hn heA)⟩
          wr_omega
        · have hsub := G.lam_submodular A X
          rw [Finset.union_comm] at hsub
          wr_omega
      have hupd_sub : ∀ X, X ⊆ 𝒯.expandTorso t C → upd X ⊆ 𝒯.expandTorso t C := by
        intro X hXC
        dsimp only [upd]
        split_ifs
        · exact sdiff_subset.trans hXC
        · exact union_subset hXC hAC
      have hAtri : G.lam A ≤ G.lam (A ∩ X₁) ∨ G.lam A ≤ G.lam (A ∩ X₂) ∨ G.lam A ≤ G.lam (A ∩ X₃) :=
        (G.isTriWellLinked_iff_union A).mp htwlA (A ∩ X₁) (A ∩ X₂) (A ∩ X₃)
          (by rw [← inter_union_distrib_left, ← inter_union_distrib_left, hU, inter_eq_left.mpr hAC])
      have hU' : upd X₁ ∪ upd X₂ ∪ upd X₃ = 𝒯.expandTorso t C := by
        apply Subset.antisymm
          (union_subset (union_subset (hupd_sub X₁ (hU ▸ subset_union_left.trans subset_union_left))
            (hupd_sub X₂ (hU ▸ subset_union_right.trans subset_union_left)))
            (hupd_sub X₃ (hU ▸ subset_union_right)))
        intro e he
        by_cases heA : e ∈ A
        · rcases hAtri with ha | ha | ha
          · exact mem_union_left _ (mem_union_left _ (by simp [upd, not_lt.mpr ha, heA]))
          · exact mem_union_left _ (mem_union_right _ (by simp [upd, not_lt.mpr ha, heA]))
          · exact mem_union_right _ (by simp [upd, not_lt.mpr ha, heA])
        · have heX : e ∈ X₁ ∪ X₂ ∪ X₃ := hU.symm ▸ he
          have hkeep : ∀ X, e ∈ X → e ∈ upd X := fun X hX => by
            dsimp only [upd]; split_ifs
            · exact mem_sdiff.mpr ⟨hX, heA⟩
            · exact mem_union_left _ hX
          rcases mem_union.mp heX with h12 | h3'
          · rcases mem_union.mp h12 with h1' | h2'
            · exact mem_union_left _ (mem_union_left _ (hkeep X₁ h1'))
            · exact mem_union_left _ (mem_union_right _ (hkeep X₂ h2'))
          · exact mem_union_right _ (hkeep X₃ h3')
      have hnosplit_u : ∀ X, ¬ isSplit u (upd X) := by
        intro X ⟨h1', h2'⟩
        dsimp only [upd] at h1' h2'
        split_ifs at h1' h2'
        · obtain ⟨e, he⟩ := h1'; exact (mem_sdiff.mp (mem_inter.mp he).2).2 (mem_inter.mp he).1
        · obtain ⟨e, he⟩ := h2'; exact (mem_sdiff.mp he).2 (mem_union_right _ (mem_sdiff.mp he).1)
      have hsame_ne : ∀ v ∈ C, v ≠ u → ∀ X, isSplit v (upd X) ↔ isSplit v X := by
        intro v hvC hvu X
        have hdj : Disjoint (𝒯.edgeSide v t) A :=
          𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp (hC hvC)) (𝒯.mem_nbr.mp (hC huC)) hvu
        have heq1 : 𝒯.edgeSide v t ∩ upd X = 𝒯.edgeSide v t ∩ X := by
          ext e; simp only [mem_inter, upd]
          split_ifs <;> simp only [mem_sdiff, mem_union]
          · exact ⟨fun ⟨hv, hx, _⟩ => ⟨hv, hx⟩, fun ⟨hv, hx⟩ => ⟨hv, hx, Finset.disjoint_left.mp hdj hv⟩⟩
          · exact ⟨fun ⟨hv, h⟩ => ⟨hv, h.resolve_right (Finset.disjoint_left.mp hdj hv)⟩,
              fun ⟨hv, hx⟩ => ⟨hv, Or.inl hx⟩⟩
        have heq2 : 𝒯.edgeSide v t \ upd X = 𝒯.edgeSide v t \ X := by
          ext e; simp only [mem_sdiff, upd]
          split_ifs <;> simp only [mem_sdiff, mem_union]
          · exact ⟨fun ⟨hv, h⟩ => ⟨hv, fun hx => h ⟨hx, Finset.disjoint_left.mp hdj hv⟩⟩,
              fun ⟨hv, hx⟩ => ⟨hv, fun ⟨h, _⟩ => hx h⟩⟩
          · exact ⟨fun ⟨hv, h⟩ => ⟨hv, fun hx => h (Or.inl hx)⟩,
              fun ⟨hv, hx⟩ => ⟨hv, fun h => h.elim hx (Finset.disjoint_left.mp hdj hv)⟩⟩
        simp only [isSplit, heq1, heq2]
      have hcnt_lt : splitCnt (upd X₁) (upd X₂) (upd X₃) < m := by
        rw [← hcnt]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro v hv
          rw [mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have hvu : v ≠ u := by
            rintro rfl
            rcases hv.2 with h | h | h
            · exact hnosplit_u X₁ h
            · exact hnosplit_u X₂ h
            · exact hnosplit_u X₃ h
          rcases hv.2 with h | h | h
          · exact Or.inl ((hsame_ne v hv.1 hvu X₁).mp h)
          · exact Or.inr (Or.inl ((hsame_ne v hv.1 hvu X₂).mp h))
          · exact Or.inr (Or.inr ((hsame_ne v hv.1 hvu X₃).mp h))
        · intro heq
          have hu_in := heq ▸ huF
          rw [mem_filter] at hu_in
          rcases hu_in.2 with h | h | h
          · exact hnosplit_u X₁ h
          · exact hnosplit_u X₂ h
          · exact hnosplit_u X₃ h
      exact ih _ hcnt_lt (upd X₁) (upd X₂) (upd X₃) hU'
        (lt_of_le_of_lt (hupd_lam X₁ (hU ▸ subset_union_left.trans subset_union_left)) h1)
        (lt_of_le_of_lt (hupd_lam X₂ (hU ▸ subset_union_right.trans subset_union_left)) h2)
        (lt_of_le_of_lt (hupd_lam X₃ (hU ▸ subset_union_right)) h3) rfl

/-! ## Single split (`IsSplitState`): torsos and internal separations -/

/-- For an `IsSplitOf 𝒯' 𝒯 t C tC tR π`, the torso of `tR` in `𝒯'` is isomorphic to
`(𝒯.torso t).contractSet C`, the torso of `tC` is isomorphic to
`(𝒯.torso t).contractSet ((𝒯.torso t).compl C)`, and every other internal torso `x' ∉ {tC, tR}`
is isomorphic to `𝒯.torso (π x')`. -/
theorem SuperbranchDecomp.isSplitOf_torsos {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι}
    {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι} (h : SuperbranchDecomp.IsSplitOf 𝒯' 𝒯 t C tC tR π) :
    (∃ fE, HGraphIso ((𝒯.torso t).contractSet C) (𝒯'.torso tR) id fE) ∧
    (∃ fE, HGraphIso ((𝒯.torso t).contractSet ((𝒯.torso t).compl C)) (𝒯'.torso tC) id fE) ∧
    (∀ x' : 𝒯'.ι, 2 ≤ 𝒯'.tree.degree x' → x' ≠ tC → x' ≠ tR →
      2 ≤ 𝒯.tree.degree (π x') ∧ ∃ fE, HGraphIso (𝒯.torso (π x')) (𝒯'.torso x') id fE) := by
  classical
  have hCt := h.contracted
  have hpi_inj : ∀ a b : 𝒯'.ι, a ≠ tC → a ≠ tR → b ≠ tC → b ≠ tR → π a = π b → a = b := by
    intro a b haC haR hbC hbR hab
    rcases hCt.map_inj_outside a b hab with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · rfl
    · exact (haC rfl).elim
    · exact (hbC rfl).elim
  have hpi_ne_t : ∀ a : 𝒯'.ι, a ≠ tC → a ≠ tR → π a ≠ t := by
    intro a haC haR hat
    have : π a = π tC := hat.trans hCt.map_u.symm
    rcases hCt.map_inj_outside a tC this with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact haC rfl
    · exact haC rfl
    · exact haR rfl
  -- Inverse on `𝒯.ι \ {t}`: for each `y ≠ t`, pick unique `lift y ≠ tC, tR` with `π (lift y) = y`.
  have hlift_ex : ∀ y : 𝒯.ι, y ≠ t → ∃ a : 𝒯'.ι, a ≠ tC ∧ a ≠ tR ∧ π a = y := by
    intro y hy
    obtain ⟨a, ha⟩ := hCt.map_surj y
    refine ⟨a, fun h1 => hy (ha ▸ h1 ▸ hCt.map_u), fun h2 => hy (ha ▸ h2 ▸ hCt.map_v), ha⟩
  let lift (y : 𝒯.ι) : 𝒯'.ι := if hy : y ≠ t then (hlift_ex y hy).choose else tC
  have hlift_spec : ∀ y (hy : y ≠ t), lift y ≠ tC ∧ lift y ≠ tR ∧ π (lift y) = y := fun y hy => by
    simp only [lift, dite_eq_left hy]; exact (hlift_ex y hy).choose_spec
  have hlift_pi : ∀ a : 𝒯'.ι, a ≠ tC → a ≠ tR → lift (π a) = a := by
    intro a haC haR
    have hne := hpi_ne_t a haC haR
    have hs := hlift_spec (π a) hne
    exact hpi_inj _ _ hs.1 hs.2.1 haC haR hs.2.2
  have hlift_inj : ∀ y₁ y₂ : 𝒯.ι, y₁ ≠ t → y₂ ≠ t → lift y₁ = lift y₂ → y₁ = y₂ := by
    intro y₁ y₂ h1 h2 heq
    rw [← (hlift_spec y₁ h1).2.2, ← (hlift_spec y₂ h2).2.2, heq]
  have hno_t_in_nbr : ∀ s ∈ (𝒯.torso t).edges, s ≠ t := fun s hs => (𝒯.mem_nbr.mp hs).ne.symm
  -- Helper: `a ~ tR` (`a ≠ tC`) iff `π a ∈ compl C`, and `a ~ tC` (`a ≠ tR`) iff `π a ∈ C`.
  have hadj_tR_iff : ∀ y : 𝒯.ι, y ∈ (𝒯.torso t).compl C → 𝒯'.tree.Adj tR (lift y) := by
    intro y hy
    have hyN : y ∈ (𝒯.torso t).edges := (HGraph.mem_compl.mp hy).1
    have hyt : y ≠ t := hno_t_in_nbr y hyN
    have hs := hlift_spec y hyt
    have hadj_ty : 𝒯.tree.Adj (π tC) (π (lift y)) := by
      rw [hCt.map_u, hs.2.2]; exact 𝒯.mem_nbr.mp hyN
    rcases (hCt.adj_iff tC (lift y)).mp hadj_ty with ⟨h1, _⟩ | ⟨_, h1 | h2, _⟩ | ⟨hpi, _, _⟩
    · exact ((HGraph.mem_compl.mp hy).2 (hs.2.2 ▸ h.nbrs_tC (lift y) h1 hs.2.1)).elim
    · exact ((HGraph.mem_compl.mp hy).2 (hs.2.2 ▸ h.nbrs_tC (lift y) h1 hs.2.1)).elim
    · exact h2
    · exact (hyt (hs.2.2.symm.trans hpi)).elim
  have hadj_tC_iff : ∀ y : 𝒯.ι, y ∈ C → 𝒯'.tree.Adj tC (lift y) := by
    intro y hy
    have hyN : y ∈ (𝒯.torso t).edges := h.C_sub hy
    have hyt : y ≠ t := hno_t_in_nbr y hyN
    have hs := hlift_spec y hyt
    have hadj_ty : 𝒯.tree.Adj (π tC) (π (lift y)) := by
      rw [hCt.map_u, hs.2.2]; exact 𝒯.mem_nbr.mp hyN
    rcases (hCt.adj_iff tC (lift y)).mp hadj_ty with ⟨h1, _⟩ | ⟨_, h1 | h2, _⟩ | ⟨hpi, _, _⟩
    · exact h1
    · exact h1
    · exact ((HGraph.mem_compl.mp (hs.2.2 ▸ h.nbrs_tR (lift y) h2 hs.1)).2 hy).elim
    · exact (hyt (hs.2.2.symm.trans hpi)).elim
  refine ⟨⟨fun o => match o with | none => tC | some y => lift y, ?_⟩,
    ⟨fun o => match o with | none => tR | some y => lift y, ?_⟩, ?_⟩
  · -- `𝒯'.torso tR ≃ (𝒯.torso t).contractSet C`
    refine ⟨fun _ _ _ _ h' => h', ?_, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      cases x₁ with
      | none =>
        cases x₂ with
        | none => rfl
        | some y₂ =>
          have hne := hno_t_in_nbr y₂ (HGraph.mem_compl.mp (some_mem_contractSet.mp hx₂)).1
          exact ((hlift_spec y₂ hne).1 heq.symm).elim
      | some y₁ =>
        have hne1 := hno_t_in_nbr y₁ (HGraph.mem_compl.mp (some_mem_contractSet.mp hx₁)).1
        cases x₂ with
        | none => exact ((hlift_spec y₁ hne1).1 heq).elim
        | some y₂ =>
          have hne2 := hno_t_in_nbr y₂ (HGraph.mem_compl.mp (some_mem_contractSet.mp hx₂)).1
          exact congrArg some (hlift_inj y₁ y₂ hne1 hne2 heq)
    · ext a
      simp only [SuperbranchDecomp.torso, SimpleGraph.mem_neighborFinset, mem_image]
      constructor
      · intro ha
        by_cases haC : a = tC
        · exact ⟨none, HGraph.none_mem_contractSet _ _, haC.symm⟩
        · have haR : a ≠ tR := ha.ne.symm
          refine ⟨some (π a), HGraph.some_mem_contractSet.mpr (h.nbrs_tR a ha haC), ?_⟩
          exact hlift_pi a haC haR
      · rintro ⟨o, ho, rfl⟩
        cases o with
        | none => exact hCt.adj_uv.symm
        | some y => exact hadj_tR_iff y (HGraph.some_mem_contractSet.mp ho)
    · intro o ho
      cases o with
      | none =>
        simp only [Finset.image_id]
        change 𝒯'.adh tC tR = (𝒯.torso t).bd C
        exact h.adh_new
      | some y =>
        simp only [Finset.image_id]
        have hyc := HGraph.some_mem_contractSet.mp ho
        have hyt := hno_t_in_nbr y (HGraph.mem_compl.mp hyc).1
        have hs := hlift_spec y hyt
        have hadj := hadj_tR_iff y hyc
        change 𝒯'.adh (lift y) tR = 𝒯.adh y t
        exact (hCt.adh_eq (lift y) tR hadj.symm (by rw [hs.2.2, hCt.map_v]; exact hyt)).symm.trans
          (by rw [hs.2.2, hCt.map_v])
  · -- `𝒯'.torso tC ≃ (𝒯.torso t).contractSet (compl C)`
    have hcc : (𝒯.torso t).compl ((𝒯.torso t).compl C) = C := HGraph.compl_compl (𝒯.torso t) h.C_sub
    have hsomeC : ∀ y, some y ∈ ((𝒯.torso t).contractSet ((𝒯.torso t).compl C)).edges → y ∈ C := fun y hy => by
      have h1 := HGraph.some_mem_contractSet.mp hy; rwa [hcc] at h1
    refine ⟨fun _ _ _ _ h' => h', ?_, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      cases x₁ with
      | none =>
        cases x₂ with
        | none => rfl
        | some y₂ =>
          have hne := hno_t_in_nbr y₂ (h.C_sub (hsomeC y₂ hx₂))
          exact ((hlift_spec y₂ hne).2.1 heq.symm).elim
      | some y₁ =>
        have hne1 := hno_t_in_nbr y₁ (h.C_sub (hsomeC y₁ hx₁))
        cases x₂ with
        | none => exact ((hlift_spec y₁ hne1).2.1 heq).elim
        | some y₂ =>
          have hne2 := hno_t_in_nbr y₂ (h.C_sub (hsomeC y₂ hx₂))
          exact congrArg some (hlift_inj y₁ y₂ hne1 hne2 heq)
    · ext a
      simp only [SuperbranchDecomp.torso, SimpleGraph.mem_neighborFinset, mem_image]
      constructor
      · intro ha
        by_cases haR : a = tR
        · exact ⟨none, HGraph.none_mem_contractSet _ _, haR.symm⟩
        · have haC : a ≠ tC := ha.ne.symm
          refine ⟨some (π a), HGraph.some_mem_contractSet.mpr ?_, hlift_pi a haC haR⟩
          change π a ∈ (𝒯.torso t).compl ((𝒯.torso t).compl C)
          rw [hcc]
          exact h.nbrs_tC a ha haR
      · rintro ⟨o, ho, rfl⟩
        cases o with
        | none => exact hCt.adj_uv
        | some y => exact hadj_tC_iff y (hsomeC y ho)
    · intro o ho
      cases o with
      | none =>
        simp only [Finset.image_id]
        change 𝒯'.adh tR tC = (𝒯.torso t).bd ((𝒯.torso t).compl C)
        rw [𝒯'.adh_symm hCt.adj_uv, h.adh_new, HGraph.bd_compl]
      | some y =>
        simp only [Finset.image_id]
        have hyC : y ∈ C := hsomeC y ho
        have hyt := hno_t_in_nbr y (h.C_sub hyC)
        have hs := hlift_spec y hyt
        have hadj := hadj_tC_iff y hyC
        change 𝒯'.adh (lift y) tC = 𝒯.adh y t
        exact (hCt.adh_eq (lift y) tC hadj.symm (by rw [hs.2.2, hCt.map_u]; exact hyt)).symm.trans
          (by rw [hs.2.2, hCt.map_u])
  · -- Other internal nodes `x' ≠ tC, tR`
    intro x' hx'deg hx'C hx'R
    have hx't : π x' ≠ t := hpi_ne_t x' hx'C hx'R
    -- Map `y ∈ N_𝒯(π x')` to the unique neighbor of `x'` projecting to `y`.
    have hnbr_ex : ∀ y ∈ 𝒯.tree.neighborFinset (π x'), ∃ a : 𝒯'.ι, 𝒯'.tree.Adj x' a ∧ π a = y := by
      intro y hy
      have hadj := 𝒯.mem_nbr.mp hy
      obtain ⟨a, ha⟩ := hCt.map_surj y
      rw [← ha] at hadj
      rcases (hCt.adj_iff x' a).mp hadj with ⟨h1, _⟩ | ⟨h2, _, _⟩ | ⟨h3, h3a | h3b, _⟩
      · exact ⟨a, h1, ha⟩
      · exact (hx't h2).elim
      · exact ⟨tC, h3a.symm, hCt.map_u.trans (h3.symm.trans ha)⟩
      · exact ⟨tR, h3b.symm, hCt.map_v.trans (h3.symm.trans ha)⟩
    let mapN (y : 𝒯.ι) : 𝒯'.ι := if hy : y ∈ 𝒯.tree.neighborFinset (π x') then (hnbr_ex y hy).choose else x'
    have hmapN_spec : ∀ y (hy : y ∈ 𝒯.tree.neighborFinset (π x')),
        𝒯'.tree.Adj x' (mapN y) ∧ π (mapN y) = y := fun y hy => by
      simp only [mapN, dite_eq_left hy]; exact (hnbr_ex y hy).choose_spec
    have hmapN_inj : Set.InjOn mapN ((𝒯.torso (π x')).edges : Set 𝒯.ι) := by
      intro y₁ h1 y₂ h2 heq
      rw [← (hmapN_spec y₁ h1).2, ← (hmapN_spec y₂ h2).2, heq]
    have hmapN_eq : (𝒯'.torso x').edges = ((𝒯.torso (π x')).edges).image mapN := by
      ext a
      simp only [SuperbranchDecomp.torso, SimpleGraph.mem_neighborFinset, mem_image]
      constructor
      · intro ha
        have hne : π x' ≠ π a := fun heq => by
          rcases hCt.map_inj_outside x' a heq with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ha.ne rfl
          · exact hx'C rfl
          · exact hx'R rfl
        have hadj_pi : 𝒯.tree.Adj (π x') (π a) := (hCt.adj_iff x' a).mpr (Or.inl ⟨ha,
          by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hx'C rfl; exact hx'R rfl]⟩)
        refine ⟨π a, hadj_pi, ?_⟩
        have hs := hmapN_spec (π a) ((SimpleGraph.mem_neighborFinset ..).mpr hadj_pi)
        -- Both `mapN (π a)` and `a` are neighbors of `x'` with the same `π`-image!
        rcases hCt.map_inj_outside (mapN (π a)) a hs.2 with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h0
        · -- `x'` cannot be adjacent to both `tC` and `tR` (would make a triangle in the tree `𝒯'`).
          exfalso
          have hT' := 𝒯'.isTree_of_adj ha
          have h1' : 𝒯'.tree.Adj x' tC := h1 ▸ hs.1
          have h2' : 𝒯'.tree.Adj x' tR := h2 ▸ ha
          let hpath1 : 𝒯'.tree.Walk tC tR := SimpleGraph.Walk.cons hCt.adj_uv SimpleGraph.Walk.nil
          let hpath2 : 𝒯'.tree.Walk tC tR :=
            SimpleGraph.Walk.cons h1'.symm (SimpleGraph.Walk.cons h2' SimpleGraph.Walk.nil)
          have hp1 : hpath1.IsPath := by simp [hpath1, hCt.adj_uv.ne]
          have hp2 : hpath2.IsPath := by
            simp [hpath2, SimpleGraph.Walk.cons_isPath_iff, Ne.symm hx'C, hx'R, hCt.adj_uv.ne]
          have heq_p := (hT'.isAcyclic.subsingleton_path tC tR).elim ⟨hpath1, hp1⟩ ⟨hpath2, hp2⟩
          have := congrArg (fun q => q.1.length) heq_p
          simp [hpath1, hpath2] at this
        · exfalso
          have hT' := 𝒯'.isTree_of_adj ha
          have h1' : 𝒯'.tree.Adj x' tR := h1 ▸ hs.1
          have h2' : 𝒯'.tree.Adj x' tC := h2 ▸ ha
          let hpath1 : 𝒯'.tree.Walk tC tR := SimpleGraph.Walk.cons hCt.adj_uv SimpleGraph.Walk.nil
          let hpath2 : 𝒯'.tree.Walk tC tR :=
            SimpleGraph.Walk.cons h2'.symm (SimpleGraph.Walk.cons h1' SimpleGraph.Walk.nil)
          have hp1 : hpath1.IsPath := by simp [hpath1, hCt.adj_uv.ne]
          have hp2 : hpath2.IsPath := by
            simp [hpath2, SimpleGraph.Walk.cons_isPath_iff, Ne.symm hx'C, hx'R, hCt.adj_uv.ne]
          have heq_p := (hT'.isAcyclic.subsingleton_path tC tR).elim ⟨hpath1, hp1⟩ ⟨hpath2, hp2⟩
          have := congrArg (fun q => q.1.length) heq_p
          simp [hpath1, hpath2] at this
      · rintro ⟨y, hy, rfl⟩
        exact (hmapN_spec y ((SimpleGraph.mem_neighborFinset ..).mpr hy)).1
    have hdeg_eq : 𝒯.tree.degree (π x') = 𝒯'.tree.degree x' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      change ((𝒯.torso (π x')).edges).card = ((𝒯'.torso x').edges).card
      rw [hmapN_eq, card_image_of_injOn hmapN_inj]
    refine ⟨hdeg_eq ▸ hx'deg, mapN, ⟨fun _ _ _ _ h' => h', hmapN_inj, hmapN_eq, fun y hy => ?_⟩⟩
    simp only [Finset.image_id]
    have hs := hmapN_spec y hy
    have hne : π (mapN y) ≠ π x' := by rw [hs.2]; exact (𝒯.mem_nbr.mp hy).ne.symm
    change 𝒯'.adh (mapN y) x' = 𝒯.adh y (π x')
    exact (hCt.adh_eq (mapN y) x' hs.1.symm hne).symm.trans (by rw [hs.2])

/-- Across `IsSplitState S S' t C mapOut`, if all internal separations of `S` are doubly
tri-well-linked of order `< k`, and `(C, C̄)` is doubly tri-well-linked of order `< k` in
`S.torsoHGraph t`, then all internal separations of `S'` are doubly tri-well-linked of order `< k`. -/
theorem isSplitState_preserves_dtwl_lt {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}
    {k : ℕ} (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    (hseps : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyTriWellLinked (hVA.valid.toSBD.edgeSide x y))
    (hC_lt : (S.torsoHGraph t).lam C.toFinset < k)
    (hC_dtwl : (S.torsoHGraph t).IsDoublyTriWellLinked C.toFinset) :
    ∀ hVA' : S'.ValidAdh G,
      ∀ x y : S'.ActiveNode, S'.activeTree.Adj x y →
        2 ≤ S'.activeTree.degree x → 2 ≤ S'.activeTree.degree y →
        (hVA'.valid.toSBD.adh x y).card < k ∧ G.IsDoublyTriWellLinked (hVA'.valid.toSBD.edgeSide x y) := by
  intro hVA'
  classical
  obtain ⟨hV', tCN', tN', π, htC, htN, hπ, _, hSO⟩ := isSplitState_valid hVA hSp
  have hEqV : hVA'.valid = hV' := Subsingleton.elim _ _
  rw [hEqV]
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht_deg : 2 ≤ S.activeTree.degree tN := hSO.deg_t
  have hφ := S.torsoHGraph_iso_toSBD_torso hVA ht_deg
  have hCsub : C.toFinset ⊆ (S.torsoHGraph tN.1).edges := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
  let C_nbrs := C.toFinset.image (arenaEdgeNbr hVA.valid tN ht_deg)
  have hC_nbrs_lt : (hVA.valid.toSBD.torso tN).lam C_nbrs < k := by
    have hlam := hφ.lam_eq hCsub
    change (hVA.valid.toSBD.torso tN).lam C_nbrs = (S.torsoHGraph t).lam C.toFinset at hlam
    wr_omega
  have hC_nbrs_dtwl : (hVA.valid.toSBD.torso tN).IsDoublyTriWellLinked C_nbrs :=
    (hφ.isDoublyTriWellLinked_iff hCsub).mpr hC_dtwl
  -- Every neighbor `u` of `tN` has `G.IsTriWellLinked (edgeSide u tN)`:
  -- if `u` is internal, by `hseps`; if `u` is a leaf, `edgeSide u tN = {e}` is a singleton!
  have hside_twl : ∀ u ∈ (hVA.valid.toSBD.torso tN).edges,
      G.IsTriWellLinked (hVA.valid.toSBD.edgeSide u tN) := by
    intro u hu
    have hadj := hVA.valid.toSBD.mem_nbr.mp hu
    by_cases hdeg : 2 ≤ S.activeTree.degree u
    · exact (hseps u tN hadj.symm hdeg ht_deg).2.1
    · -- `u` is a leaf, so `edgeSide u tN` is a singleton `{e}` (trivially tri-well-linked!).
      have hlf : hVA.valid.toSBD.tree.degree u ≤ 1 := by
        change S.activeTree.degree u ≤ 1; wr_omega
      rw [hVA.valid.toSBD.edgeSide_leaf hlf hadj.symm]
      intro B₁ B₂ B₃ hU _ _ _
      have he_in : hVA.valid.toSBD.leafVal u hlf ∈ B₁ ∪ B₂ ∪ B₃ := hU.symm ▸ mem_singleton_self _
      have hsub_eq : ∀ B : Finset ℕ, B ⊆ {hVA.valid.toSBD.leafVal u hlf} →
          hVA.valid.toSBD.leafVal u hlf ∈ B → B = {hVA.valid.toSBD.leafVal u hlf} := fun B hB hm =>
        Subset.antisymm hB (singleton_subset_iff.mpr hm)
      rcases mem_union.mp he_in with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact Or.inl (by rw [hsub_eq B₁ (hU ▸ subset_union_left.trans subset_union_left) h1])
        · exact Or.inr (Or.inl (by rw [hsub_eq B₂ (hU ▸ subset_union_right.trans subset_union_left) h2]))
      · exact Or.inr (Or.inr (by rw [hsub_eq B₃ (hU ▸ subset_union_right) h3]))
  have hnew_dtwl : G.IsDoublyTriWellLinked (hV'.toSBD.edgeSide tCN' tN') := by
    have hnew_eq : hV'.toSBD.edgeSide tCN' tN' = hVA.valid.toSBD.expandTorso tN C_nbrs := by
      have h1 := SuperbranchDecomp.isSplitOf_edgeSide_new hSO
      have h2 : hVA.valid.toSBD.expandTorso tN C_nbrs =
          C_nbrs.biUnion (fun s => hVA.valid.toSBD.edgeSide s tN) := by
        unfold SuperbranchDecomp.expandTorso
        have hsub : C_nbrs ⊆ hVA.valid.toSBD.tree.neighborFinset tN := hSO.C_sub
        ext e; simp only [mem_biUnion]
        constructor
        · rintro ⟨s, hs, he⟩; exact ⟨s, (mem_inter.mp hs).1, he⟩
        · rintro ⟨s, hs, he⟩; exact ⟨s, mem_inter.mpr ⟨hs, hsub hs⟩, he⟩
      exact h1.trans h2.symm
    rw [hnew_eq]
    refine ⟨hVA.valid.toSBD.expandTorso_isTriWellLinked_of_mem ht_deg hSO.C_sub
        (fun u hu => hside_twl u (hSO.C_sub hu)) hC_nbrs_dtwl.1, ?_⟩
    have hc_eq : G.compl (hVA.valid.toSBD.expandTorso tN C_nbrs) =
        hVA.valid.toSBD.expandTorso tN ((hVA.valid.toSBD.torso tN).compl C_nbrs) :=
      (hVA.valid.toSBD.expandTorso_compl ht_deg hSO.C_sub).symm
    rw [hc_eq]
    exact hVA.valid.toSBD.expandTorso_isTriWellLinked_of_mem ht_deg
      ((hVA.valid.toSBD.torso tN).compl_subset C_nbrs)
      (fun u hu => hside_twl u ((hVA.valid.toSBD.torso tN).compl_subset C_nbrs hu))
      hC_nbrs_dtwl.2
  have hnew_lt : (hV'.toSBD.adh tCN' tN').card < k := by
    rw [hSO.adh_new]; exact hC_nbrs_lt
  intro x y hxy hx hy
  by_cases hnew : (x = tCN' ∧ y = tN') ∨ (x = tN' ∧ y = tCN')
  · rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hnew_lt, hnew_dtwl⟩
    · have hadh_s : hV'.toSBD.adh x y = hV'.toSBD.adh y x := hV'.toSBD.adh_symm hxy.symm
      have hside_s : hV'.toSBD.edgeSide x y = G.compl (hV'.toSBD.edgeSide y x) :=
        hV'.toSBD.edgeSide_symm hxy.symm
      refine ⟨by rw [hadh_s]; exact hnew_lt, ?_⟩
      rw [hside_s]
      have hcc := G.compl_compl (hV'.toSBD.edgeSide_subset y x)
      exact ⟨hnew_dtwl.2, hcc.symm ▸ hnew_dtwl.1⟩
  · have hne : π x ≠ π y := fun heq => by
      rcases hSO.contracted.map_inj_outside x y heq with rfl | h1 | h2
      · exact hxy.ne rfl
      · exact hnew (Or.inl h1)
      · exact hnew (Or.inr h2)
    have hxy_old : S.activeTree.Adj (π x) (π y) :=
      (hSO.contracted.adj_iff x y).mpr (Or.inl ⟨hxy, hnew⟩)
    have hside_eq : hV'.toSBD.edgeSide x y = hVA.valid.toSBD.edgeSide (π x) (π y) :=
      SuperbranchDecomp.isSplitOf_edgeSide_eq hSO hxy hne
    have hadh_eq : hV'.toSBD.adh x y = hVA.valid.toSBD.adh (π x) (π y) :=
      (hSO.contracted.adh_eq x y hxy hne).symm
    have hdeg_pi : ∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z → 2 ≤ S.activeTree.degree (π z) := by
      intro z hz
      by_cases hzC : z = tCN'
      · rw [hzC, hSO.contracted.map_u]; exact ht_deg
      · by_cases hzR : z = tN'
        · rw [hzR, hSO.contracted.map_v]; exact ht_deg
        · exact ((SuperbranchDecomp.isSplitOf_torsos hSO).2.2 z hz hzC hzR).1
    rw [hadh_eq, hside_eq]
    exact hseps (π x) (π y) hxy_old (hdeg_pi x hx) (hdeg_pi y hy)

/-! ## Node replacement (`IsReplacedState`): torsos and internal separations -/

private lemma validSLL_eq_slotWalk' {hd : ℕ} {nxt : List ℕ} {cap fuel : ℕ} {slots : List ℕ}
    (hsll : ValidSLL hd nxt cap slots) (hcap : cap ≤ fuel) :
    slots = slotWalk nxt fuel hd :=
  slotWalk_eq_of_validSLL hsll hcap

set_option maxHeartbeats 800000 in
/-- Across `IsReplacedState S St S' t nodeMap`, every internal torso of `S'` is isomorphic either
to an old internal torso `u ≠ t` of `S` or to an internal torso `x` of `St`, and every internal
separation of `S'` is either an old internal separation of `S` or the expansion of an internal
separation of `St` (so order `< k` and doubly well-linkedness are preserved by Lemma 6.3). -/
theorem isReplacedState_torsos_and_seps {G : HGraph ℕ ℕ} {S St S' : SBDState}
    {t : ℕ} {nodeMap : List ℕ} {k : ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap)
    (hsepsS : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y))
    (hsepsSt : ∀ x y : St.ActiveNode, St.activeTree.Adj x y →
      2 ≤ St.activeTree.degree x → 2 ≤ St.activeTree.degree y →
      (hVAt.valid.toSBD.adh x y).card < k ∧
        (S.torsoHGraph t).IsDoublyWellLinked (hVAt.valid.toSBD.edgeSide x y)) :
    ∀ hVA' : S'.ValidAdh G,
      (∀ x' y' : S'.ActiveNode, S'.activeTree.Adj x' y' →
        2 ≤ S'.activeTree.degree x' → 2 ≤ S'.activeTree.degree y' →
        (hVA'.valid.toSBD.adh x' y').card < k ∧ G.IsDoublyWellLinked (hVA'.valid.toSBD.edgeSide x' y')) ∧
      (∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
        (∃ u : S.ActiveNode, u.1 = z.1 ∧ u.1 ≠ t ∧ 2 ≤ S.activeTree.degree u ∧
          ∃ fV fE, HGraphIso (hVA.valid.toSBD.torso u) (hVA'.valid.toSBD.torso z) fV fE) ∨
        (∃ x : St.ActiveNode, 2 ≤ St.activeTree.degree x ∧
          ∃ fV fE, HGraphIso (hVAt.valid.toSBD.torso x) (hVA'.valid.toSBD.torso z) fV fE)) := by
  classical
  intro hVA'
  let hV := hVA.valid
  let hVt := hVAt.valid
  let hV' := hVA'.valid
  have hV'_eq : hV' = replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR := Subsingleton.elim _ _
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  let inl : {u : S.ActiveNode // u ≠ tNode} → S'.ActiveNode := fun u =>
    have hlt : u.1.1 < S.nodeNext := hV.active_lt u.1.1 u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    ⟨u.1.1, hR.caps.1.symm ▸ u.1.2.1, (hR.node_old u.1.1 hlt hne).1.trans u.1.2.2⟩
  let inr : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x} → S'.ActiveNode := fun x =>
    have hlt : x.1.1 < St.nodeNext := hVt.active_lt x.1.1 x.1.2.1 x.1.2.2
    have hl0 : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnm := hR.node_new x.1.1 hlt x.1.2.2 hl0
    have hclt := countIntNodes_lt_of_int St hlt ⟨x.1.2.2, hl0⟩
    ⟨nodeMap.getD x.1.1 0,
     lt_of_lt_of_le (by rw [hnm.1, hR.nodeNext_eq]; wr_omega) hR.structV.nodeNext_le,
     by rw [hnm.1]; exact hnm.2.1⟩
  have hphi_fwd := replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} → {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    fun ℓ => ⟨(hphi_fwd ℓ).choose, (hphi_fwd ℓ).choose_spec.1⟩
  let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃ {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    Equiv.ofBijective φ_to (replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR)
  have hRepG := replacedValid_isReplacedGraph hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inl := replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inr := replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  have hisTree' : S'.activeTree.IsTree := hRepG.isTree_of_replace hV.isTree hVt.isTree
  -- Helper: `leafVal` matches under `inl`.
  have hleaf_inl : ∀ (u : {u : S.ActiveNode // u ≠ tNode}),
      S'.activeTree.degree (inl u) ≤ 1 ↔ S.activeTree.degree u.1 ≤ 1 := fun u => by rw [hdeg_inl u]
  have hleaf_edge_inl : ∀ (u : {u : S.ActiveNode // u ≠ tNode}),
      S'.nLeafEdge.getD (inl u).1 0 = S.nLeafEdge.getD u.1.1 0 := fun u =>
    (hR.node_old _ (hV.active_lt _ u.1.2.1 u.1.2.2) (fun h => u.2 (Subtype.ext h))).2.2.1
  -- Leaf characterization of `edgeSide`:
  have hmem_side_S : ∀ (a b : S.ActiveNode) (e : ℕ),
      e ∈ hV.toSBD.edgeSide a b ↔
        ∃ w : S.ActiveNode, (w ∈ treeBranch S.activeTree b a ∧ S.activeTree.degree w ≤ 1) ∧
          S.nLeafEdge.getD w.1 0 = e := fun a b e => by
    refine (hV.toSBD.mem_edgeSide (s := a) (t := b)).trans ?_
    constructor
    · rintro ⟨he, hm⟩
      let w := hV.toSBD.lmap.symm ⟨e, he⟩
      exact ⟨w.1, ⟨hm, w.2⟩, congrArg Subtype.val (hV.toSBD.lmap.apply_symm_apply ⟨e, he⟩)⟩
    · rintro ⟨w, ⟨hm, hlf⟩, rfl⟩
      refine ⟨hV.leaf_mem w hlf, ?_⟩
      have hEq : hV.toSBD.lmap.symm ⟨S.nLeafEdge.getD w.1 0, hV.leaf_mem w hlf⟩ = ⟨w, hlf⟩ :=
        hV.toSBD.lmap.symm_apply_apply ⟨w, hlf⟩
      rwa [hEq]
  have hmem_side_S' : ∀ (a b : S'.ActiveNode) (e : ℕ),
      e ∈ hV'.toSBD.edgeSide a b ↔
        ∃ w : S'.ActiveNode, (w ∈ treeBranch S'.activeTree b a ∧ S'.activeTree.degree w ≤ 1) ∧
          S'.nLeafEdge.getD w.1 0 = e := fun a b e => by
    refine (hV'.toSBD.mem_edgeSide (s := a) (t := b)).trans ?_
    constructor
    · rintro ⟨he, hm⟩
      let w := hV'.toSBD.lmap.symm ⟨e, he⟩
      exact ⟨w.1, ⟨hm, w.2⟩, congrArg Subtype.val (hV'.toSBD.lmap.apply_symm_apply ⟨e, he⟩)⟩
    · rintro ⟨w, ⟨hm, hlf⟩, rfl⟩
      refine ⟨hV'.leaf_mem w hlf, ?_⟩
      have hEq : hV'.toSBD.lmap.symm ⟨S'.nLeafEdge.getD w.1 0, hV'.leaf_mem w hlf⟩ = ⟨w, hlf⟩ :=
        hV'.toSBD.lmap.symm_apply_apply ⟨w, hlf⟩
      rwa [hEq]
  have hmem_side_St : ∀ (a b : St.ActiveNode) (e : ℕ),
      e ∈ hVt.toSBD.edgeSide a b ↔
        ∃ w : St.ActiveNode, (w ∈ treeBranch St.activeTree b a ∧ St.activeTree.degree w ≤ 1) ∧
          St.nLeafEdge.getD w.1 0 = e := fun a b e => by
    refine (hVt.toSBD.mem_edgeSide (s := a) (t := b)).trans ?_
    constructor
    · rintro ⟨he, hm⟩
      let w := hVt.toSBD.lmap.symm ⟨e, he⟩
      exact ⟨w.1, ⟨hm, w.2⟩, congrArg Subtype.val (hVt.toSBD.lmap.apply_symm_apply ⟨e, he⟩)⟩
    · rintro ⟨w, ⟨hm, hlf⟩, rfl⟩
      refine ⟨hVt.leaf_mem w hlf, ?_⟩
      have hEq : hVt.toSBD.lmap.symm ⟨St.nLeafEdge.getD w.1 0, hVt.leaf_mem w hlf⟩ = ⟨w, hlf⟩ :=
        hVt.toSBD.lmap.symm_apply_apply ⟨w, hlf⟩
      rwa [hEq]
  -- Every leaf of `S'` is `inl w` for a leaf `w ≠ tNode` of `S`.
  have hleaf_S'_is_inl : ∀ z : S'.ActiveNode, S'.activeTree.degree z ≤ 1 →
      ∃ w : {u : S.ActiveNode // u ≠ tNode}, z = inl w := by
    intro z hz
    rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨w, rfl⟩
    · rw [hdeg_inr x] at hz; have := x.2; wr_omega
  have hphi_nbr : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      (φ ℓ).1 = arenaEdgeNbr hV tNode ht_deg (St.nLeafEdge.getD ℓ.1.1 0) := by
    intro ℓ
    have he_mem : St.nLeafEdge.getD ℓ.1.1 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem ℓ.1 ℓ.2
    apply Subtype.ext
    rw [arenaEdgeNbr_val hV ht_deg he_mem]
    exact (hphi_fwd ℓ).choose_spec.2
  constructor
  · -- Part 1: internal separations of `S'`.
    intro z₁ z₂ hz12 hz1 hz2
    rcases hRepG.cover z₁ with ⟨u₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
    rcases hRepG.cover z₂ with ⟨u₂, rfl⟩ | ⟨x₂, rfl⟩
    · -- Both `inl`: old internal edge of `S`!
      have hadjS : S.activeTree.Adj u₁.1 u₂.1 := (hRepG.adj_ext u₁ u₂).mp hz12
      rw [hdeg_inl u₁] at hz1; rw [hdeg_inl u₂] at hz2
      have hside : hV'.toSBD.edgeSide (inl u₁) (inl u₂) = hV.toSBD.edgeSide u₁.1 u₂.1 := by
        ext e; rw [hmem_side_S', hmem_side_S]
        constructor
        · rintro ⟨z, ⟨hzb, hzlf⟩, hze⟩
          obtain ⟨w, rfl⟩ := hleaf_S'_is_inl z hzlf
          exact ⟨w.1, ⟨(hRepG.mem_treeBranch_ext hV.isTree hisTree' hadjS.symm w).mp hzb,
            (hleaf_inl w).mp hzlf⟩, (hleaf_edge_inl w).symm.trans hze⟩
        · rintro ⟨w, ⟨hwb, hwlf⟩, hwe⟩
          have hwne : w ≠ tNode := fun h => by
            rw [h] at hwlf
            have hlt : S.activeTree.degree tNode ≤ 1 := by convert hwlf
            have hge : 2 ≤ S.activeTree.degree tNode := ht_deg
            wr_omega
          exact ⟨inl ⟨w, hwne⟩,
            ⟨(hRepG.mem_treeBranch_ext hV.isTree hisTree' hadjS.symm ⟨w, hwne⟩).mpr hwb,
             (hleaf_inl ⟨w, hwne⟩).mpr hwlf⟩, (hleaf_edge_inl ⟨w, hwne⟩).trans hwe⟩
      have hadh : hV'.toSBD.adh (inl u₁) (inl u₂) = hV.toSBD.adh u₁.1 u₂.1 := by
        unfold SuperbranchDecomp.adh; rw [hside]
      rw [hadh, hside]; exact hsepsS u₁.1 u₂.1 hadjS hz1 hz2
    · -- `inl u₁ ~ inr x₂`: rewired edge `(u₁, t)`!
      obtain ⟨hu1t, hx2l⟩ := (hRepG.adj_cross u₁ x₂).mp hz12
      rw [hdeg_inl u₁] at hz1
      have hside : hV'.toSBD.edgeSide (inl u₁) (inr x₂) = hV.toSBD.edgeSide u₁.1 tNode := by
        ext e; rw [hmem_side_S', hmem_side_S]
        constructor
        · rintro ⟨z, ⟨hzb, hzlf⟩, hze⟩
          obtain ⟨w, rfl⟩ := hleaf_S'_is_inl z hzlf
          exact ⟨w.1, ⟨(hRepG.mem_treeBranch_rewire hV.isTree hisTree' hu1t hx2l w).mp hzb,
            (hleaf_inl w).mp hzlf⟩, (hleaf_edge_inl w).symm.trans hze⟩
        · rintro ⟨w, ⟨hwb, hwlf⟩, hwe⟩
          have hwne : w ≠ tNode := fun h => by
            rw [h] at hwlf
            have hlt : S.activeTree.degree tNode ≤ 1 := by convert hwlf
            have hge : 2 ≤ S.activeTree.degree tNode := ht_deg
            wr_omega
          exact ⟨inl ⟨w, hwne⟩,
            ⟨(hRepG.mem_treeBranch_rewire hV.isTree hisTree' hu1t hx2l ⟨w, hwne⟩).mpr hwb,
             (hleaf_inl ⟨w, hwne⟩).mpr hwlf⟩, (hleaf_edge_inl ⟨w, hwne⟩).trans hwe⟩
      have hadh : hV'.toSBD.adh (inl u₁) (inr x₂) = hV.toSBD.adh u₁.1 tNode := by
        unfold SuperbranchDecomp.adh; rw [hside]
      rw [hadh, hside]; exact hsepsS u₁.1 tNode hu1t.symm hz1 ht_deg
    · -- `inr x₁ ~ inl u₂`: rewired edge `(t, u₂)`!
      obtain ⟨hu2t, hx1l⟩ := (hRepG.adj_cross u₂ x₁).mp hz12.symm
      rw [hdeg_inl u₂] at hz2
      have hside_rev : hV'.toSBD.edgeSide (inl u₂) (inr x₁) = hV.toSBD.edgeSide u₂.1 tNode := by
        ext e; rw [hmem_side_S', hmem_side_S]
        constructor
        · rintro ⟨z, ⟨hzb, hzlf⟩, hze⟩
          obtain ⟨w, rfl⟩ := hleaf_S'_is_inl z hzlf
          exact ⟨w.1, ⟨(hRepG.mem_treeBranch_rewire hV.isTree hisTree' hu2t hx1l w).mp hzb,
            (hleaf_inl w).mp hzlf⟩, (hleaf_edge_inl w).symm.trans hze⟩
        · rintro ⟨w, ⟨hwb, hwlf⟩, hwe⟩
          have hwne : w ≠ tNode := fun h => by
            rw [h] at hwlf
            have hlt : S.activeTree.degree tNode ≤ 1 := by convert hwlf
            have hge : 2 ≤ S.activeTree.degree tNode := ht_deg
            wr_omega
          exact ⟨inl ⟨w, hwne⟩,
            ⟨(hRepG.mem_treeBranch_rewire hV.isTree hisTree' hu2t hx1l ⟨w, hwne⟩).mpr hwb,
             (hleaf_inl ⟨w, hwne⟩).mpr hwlf⟩, (hleaf_edge_inl ⟨w, hwne⟩).trans hwe⟩
      have hside : hV'.toSBD.edgeSide (inr x₁) (inl u₂) = hV.toSBD.edgeSide tNode u₂.1 :=
        (hV'.toSBD.edgeSide_symm hz12.symm).trans
          ((congrArg G.compl hside_rev).trans (hV.toSBD.edgeSide_symm hu2t.symm).symm)
      have hadh : hV'.toSBD.adh (inr x₁) (inl u₂) = hV.toSBD.adh tNode u₂.1 := by
        unfold SuperbranchDecomp.adh; rw [hside]
      rw [hadh, hside]; exact hsepsS tNode u₂.1 hu2t ht_deg hz2
    · -- Both `inr`: internal edge `(x₁, x₂)` of `St`!
      have hadjSt : St.activeTree.Adj x₁.1 x₂.1 := (hRepG.adj_int x₁ x₂).mp hz12
      let D_arena : Finset ℕ := hVt.toSBD.edgeSide x₁.1 x₂.1
      have hD_sub : D_arena ⊆ (S.torsoHGraph t).edges := hVt.toSBD.edgeSide_subset x₁.1 x₂.1
      let D_nbrs : Finset hV.toSBD.ι := D_arena.image (arenaEdgeNbr hV tNode ht_deg)
      have hφt := S.torsoHGraph_iso_toSBD_torso hVA ht_deg
      have hD_nbrs_sub : D_nbrs ⊆ (hV.toSBD.torso tNode).edges := by
        have hed := hφt.edges_eq
        change (hV.toSBD.torso tNode).edges = (S.torsoHGraph t).edges.image (arenaEdgeNbr hV tNode ht_deg) at hed
        rw [hed]; exact image_subset_image hD_sub
      -- `edgeSide (inr x₁) (inr x₂) = hV.toSBD.expandTorso tNode D_nbrs`!
      have hside_eq : hV'.toSBD.edgeSide (inr x₁) (inr x₂) = hV.toSBD.expandTorso tNode D_nbrs := by
        ext e
        rw [hmem_side_S']
        simp only [SuperbranchDecomp.expandTorso, mem_biUnion]
        constructor
        · rintro ⟨z, ⟨hzb, hzlf⟩, hze⟩
          obtain ⟨w, rfl⟩ := hleaf_S'_is_inl z hzlf
          have hw_lf : S.activeTree.degree w.1 ≤ 1 := (hleaf_inl w).mp hzlf
          have heG : e ∈ G.edges := hze ▸ (hleaf_edge_inl w).symm ▸ hV.leaf_mem w.1 hw_lf
          have heU : e ∈ (hV.toSBD.tree.neighborFinset tNode).biUnion (fun u => hV.toSBD.edgeSide u tNode) :=
            (hV.toSBD.biUnion_edgeSide_eq_edges ht_deg).symm ▸ heG
          obtain ⟨u, huN, heu⟩ := mem_biUnion.mp heU
          have htu : S.activeTree.Adj tNode u := hV.toSBD.mem_nbr.mp huN
          have hu_ne : u ≠ tNode := htu.ne.symm
          have hwu : w.1 ∈ treeBranch S.activeTree tNode u := by
            obtain ⟨w', ⟨hw'b, hw'lf⟩, hw'e⟩ := (hmem_side_S u tNode e).mp heu
            have hww' : w' = w.1 := hV.leaf_inj w' w.1 hw'lf hw_lf
              (hw'e.trans (hze.symm.trans (hleaf_edge_inl w)))
            exact hww' ▸ hw'b
          have hℓ_br : (φ.symm ⟨u, htu⟩).1 ∈ treeBranch St.activeTree x₂.1 x₁.1 :=
            (hRepG.mem_treeBranch_int hV.isTree hVt.isTree hisTree' hadjSt.symm (u := ⟨u, hu_ne⟩) htu hwu).mp hzb
          have hu_in_D : u ∈ D_nbrs := by
            refine mem_image.mpr ⟨St.nLeafEdge.getD (φ.symm ⟨u, htu⟩).1.1 0, ?_, ?_⟩
            · exact (hmem_side_St x₁.1 x₂.1 _).mpr ⟨(φ.symm ⟨u, htu⟩).1, ⟨hℓ_br, (φ.symm ⟨u, htu⟩).2⟩, rfl⟩
            · rw [← hphi_nbr (φ.symm ⟨u, htu⟩)]; simp
          exact ⟨u, mem_inter.mpr ⟨hu_in_D, huN⟩, heu⟩
        · rintro ⟨u, huI, heu⟩
          obtain ⟨huD, huN⟩ := mem_inter.mp huI
          have htu : S.activeTree.Adj tNode u := hV.toSBD.mem_nbr.mp huN
          have hu_ne : u ≠ tNode := htu.ne.symm
          obtain ⟨ea, heaD, hua⟩ := mem_image.mp huD
          obtain ⟨ℓ, ⟨hℓb, hℓlf⟩, hℓe⟩ := (hmem_side_St x₁.1 x₂.1 ea).mp heaD
          have hφℓ : φ ⟨ℓ, hℓlf⟩ = ⟨u, htu⟩ := Subtype.ext (by
            rw [hphi_nbr ⟨ℓ, hℓlf⟩, hℓe, hua])
          have hφ_symm : (φ.symm ⟨u, htu⟩).1 = ℓ := by
            rw [← hφℓ, Equiv.symm_apply_apply]
          obtain ⟨w, ⟨hwb, hwlf⟩, hwe⟩ := (hmem_side_S u tNode e).mp heu
          have hwne : w ≠ tNode := fun h => by
            rw [h] at hwlf
            have hlt : S.activeTree.degree tNode ≤ 1 := by convert hwlf
            have hge : 2 ≤ S.activeTree.degree tNode := ht_deg
            wr_omega
          refine ⟨inl ⟨w, hwne⟩, ⟨?_, (hleaf_inl ⟨w, hwne⟩).mpr hwlf⟩, (hleaf_edge_inl ⟨w, hwne⟩).trans hwe⟩
          exact (hRepG.mem_treeBranch_int hV.isTree hVt.isTree hisTree' hadjSt.symm (u := ⟨u, hu_ne⟩) htu hwb).mpr
            (hφ_symm ▸ hℓb)
      -- Now transfer `< k` and `IsDoublyWellLinked` via `hsepsSt` and Lemma 6.3!
      obtain ⟨hSt_lt, hSt_dwl⟩ := hsepsSt x₁.1 x₂.1 hadjSt x₁.2 x₂.2
      have hD_nbrs_lt : (hV.toSBD.torso tNode).lam D_nbrs < k := by
        have hlam := (hφt.lam_eq hD_sub).symm
        have hlam' : (S.torsoHGraph t).lam D_arena = (hV.toSBD.torso tNode).lam D_nbrs := by
          convert hlam using 2
        have hSt_lt' : (S.torsoHGraph t).lam D_arena < k := hSt_lt
        wr_omega
      have hD_nbrs_dwl : (hV.toSBD.torso tNode).IsDoublyWellLinked D_nbrs := by
        have hwl1 : (hV.toSBD.torso tNode).IsWellLinked D_nbrs := by
          have h := (hφt.isWellLinked_iff hD_sub).mpr hSt_dwl.1
          have heq : D_nbrs = D_arena.image (arenaEdgeNbr hVA.valid tNode ht_deg) := by
            ext z; rfl
          rw [heq]; exact h
        have hwl2 : (hV.toSBD.torso tNode).IsWellLinked ((hV.toSBD.torso tNode).compl D_nbrs) := by
          have hc := hφt.compl_eq hD_sub
          have h := (hφt.isWellLinked_iff ((S.torsoHGraph t).compl_subset D_arena)).mpr hSt_dwl.2
          have heq : (hV.toSBD.torso tNode).compl D_nbrs =
              ((S.torsoHGraph t).compl D_arena).image (arenaEdgeNbr hVA.valid tNode ht_deg) := by
            ext z
            change z ∈ (hVA.valid.toSBD.torso ⟨t, ht_cap, ht_act⟩).compl
                (D_arena.image (arenaEdgeNbr hVA.valid ⟨t, ht_cap, ht_act⟩ ht_deg)) ↔ _
            rw [hc]
            rfl
          rw [heq]; exact h
        exact ⟨hwl1, hwl2⟩
      have hside_wl : ∀ u ∈ (hV.toSBD.torso tNode).edges, G.IsWellLinked (hV.toSBD.edgeSide u tNode) := by
        intro u hu
        have hadj := hV.toSBD.mem_nbr.mp hu
        by_cases hdeg : 2 ≤ hV.toSBD.tree.degree u
        · have hdegS : 2 ≤ S.activeTree.degree u := by
            have heq : S.activeTree.degree u = hV.toSBD.tree.degree u := by
              unfold SimpleGraph.degree; congr 1
            wr_omega
          exact (hsepsS u tNode hadj.symm hdegS ht_deg).2.1
        · have hlf : hV.toSBD.tree.degree u ≤ 1 := by wr_omega
          rw [hV.toSBD.edgeSide_leaf hlf hadj.symm]
          intro B₁ B₂ hU _
          have hm : hV.toSBD.leafVal u hlf ∈ B₁ ∪ B₂ := hU.symm ▸ mem_singleton_self _
          rcases mem_union.mp hm with h1 | h2
          · exact Or.inl (by rw [Subset.antisymm (hU ▸ subset_union_left) (singleton_subset_iff.mpr h1)])
          · exact Or.inr (by rw [Subset.antisymm (hU ▸ subset_union_right) (singleton_subset_iff.mpr h2)])
      refine ⟨?_, ?_⟩
      · change G.lam (hV'.toSBD.edgeSide (inr x₁) (inr x₂)) < k
        rw [hside_eq, ← hV.toSBD.lam_torso ht_deg hD_nbrs_sub]
        exact hD_nbrs_lt
      · rw [hside_eq]
        refine ⟨hV.toSBD.expandTorso_isWellLinked_of_mem ht_deg hD_nbrs_sub
            (fun u hu => hside_wl u (hD_nbrs_sub hu)) hD_nbrs_dwl.1, ?_⟩
        rw [← hV.toSBD.expandTorso_compl ht_deg hD_nbrs_sub]
        exact hV.toSBD.expandTorso_isWellLinked_of_mem ht_deg
          ((hV.toSBD.torso tNode).compl_subset D_nbrs)
          (fun u hu => hside_wl u ((hV.toSBD.torso tNode).compl_subset D_nbrs hu))
          hD_nbrs_dwl.2
  · -- Part 2: torsos of `S'`.
    intro z hz
    rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
    · left
      have hu_ne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
      have hu_deg : 2 ≤ S.activeTree.degree u.1 := by rwa [hdeg_inl u] at hz
      refine ⟨u.1, rfl, hu_ne, hu_deg, ?_⟩
      -- `S'.torsoHGraph (inl u).1 = S.torsoHGraph u.1.1`, and `S'.vGlob = S.vGlob` on `S.torsoVertSet u.1.1`!
      have hth_eq := isReplacedState_other_torsoHGraph_eq hV ht_cap ht_act ht_deg hVt hR
        u.1.2.1 u.1.2.2 hu_ne hu_deg
      -- Compose inverse of `S.torsoHGraph_iso_toSBD_torso u` with `S'.torsoHGraph_iso_toSBD_torso (inl u)`!
      have hφ1 := S.torsoHGraph_iso_toSBD_torso hVA hu_deg
      have hφ2 := S'.torsoHGraph_iso_toSBD_torso hVA' hz
      -- Build direct iso `hV.toSBD.torso u.1 ≃ hV'.toSBD.torso (inl u)` using `id` on vertices!
      have hex_e : ∀ s ∈ (hV.toSBD.torso u.1).edges, ∃ ea ∈ (S.torsoHGraph u.1.1).edges,
          arenaEdgeNbr hV u.1 hu_deg ea = s := fun s hs => by
        rw [hφ1.edges_eq] at hs; exact mem_image.mp hs
      let fE : S.ActiveNode → S'.ActiveNode := fun s =>
        if hs : s ∈ (hV.toSBD.torso u.1).edges then
          arenaEdgeNbr hV' (inl u) hz (hex_e s hs).choose
        else inl u
      refine ⟨id, fE, ⟨fun _ _ _ _ h => h, ?_, ?_, ?_⟩⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hfe1 : fE s₁ = arenaEdgeNbr hV' (inl u) hz (hex_e s₁ hs₁).choose := by
          dsimp only [fE]; exact dite_eq_left hs₁
        have hfe2 : fE s₂ = arenaEdgeNbr hV' (inl u) hz (hex_e s₂ hs₂).choose := by
          dsimp only [fE]; exact dite_eq_left hs₂
        rw [hfe1, hfe2] at heq
        have h1 := (hex_e s₁ hs₁).choose_spec
        have h2 := (hex_e s₂ hs₂).choose_spec
        have h1' : (hex_e s₁ hs₁).choose ∈ (S'.torsoHGraph (inl u).1).edges := by
          change _ ∈ (S'.torsoHGraph u.1.1).edges; rw [hth_eq]; exact h1.1
        have h2' : (hex_e s₂ hs₂).choose ∈ (S'.torsoHGraph (inl u).1).edges := by
          change _ ∈ (S'.torsoHGraph u.1.1).edges; rw [hth_eq]; exact h2.1
        have hea := hφ2.injE h1' h2' heq
        rw [← h1.2, ← h2.2, hea]
      · ext s'
        constructor
        · intro hs'
          rw [hφ2.edges_eq] at hs'
          obtain ⟨ea, hea', rfl⟩ := mem_image.mp hs'
          have hea : ea ∈ (S.torsoHGraph u.1.1).edges := by
            change ea ∈ (S'.torsoHGraph u.1.1).edges at hea'; rwa [hth_eq] at hea'
          let s := arenaEdgeNbr hV u.1 hu_deg ea
          have hs : s ∈ (hV.toSBD.torso u.1).edges := hφ1.edges_eq ▸ mem_image_of_mem _ hea
          refine mem_image.mpr ⟨s, hs, ?_⟩
          have hfe : fE s = arenaEdgeNbr hV' (inl u) hz (hex_e s hs).choose := by
            dsimp only [fE]; exact dite_eq_left hs
          rw [hfe]
          have hch := (hex_e s hs).choose_spec
          have hea_eq := hφ1.injE hch.1 hea hch.2
          rw [hea_eq]
        · intro hs'
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
          have hfe : fE s = arenaEdgeNbr hV' (inl u) hz (hex_e s hs).choose := by
            dsimp only [fE]; exact dite_eq_left hs
          rw [hfe]
          have hch := (hex_e s hs).choose_spec
          have h1' : (hex_e s hs).choose ∈ (S'.torsoHGraph (inl u).1).edges := by
            change _ ∈ (S'.torsoHGraph u.1.1).edges; rw [hth_eq]; exact hch.1
          exact hφ2.edges_eq ▸ mem_image_of_mem _ h1'
      · intro s hs
        have hfe : fE s = arenaEdgeNbr hV' (inl u) hz (hex_e s hs).choose := by
          dsimp only [fE]; exact dite_eq_left hs
        change (hV'.toSBD.torso (inl u)).inc (fE s) = ((hV.toSBD.torso u.1).inc s).image id
        rw [Finset.image_id, hfe]
        have hch := (hex_e s hs).choose_spec
        have hea : (hex_e s hs).choose ∈ (S.torsoHGraph u.1.1).edges := hch.1
        have hea' : (hex_e s hs).choose ∈ (S'.torsoHGraph (inl u).1).edges := by
          change _ ∈ (S'.torsoHGraph u.1.1).edges; rw [hth_eq]; exact hea
        have h1 : (hV'.toSBD.torso (inl u)).inc (arenaEdgeNbr hV' (inl u) hz (hex_e s hs).choose) =
            ((S'.torsoHGraph (inl u).1).inc (hex_e s hs).choose).image (fun lv => S'.vGlob.getD lv 0) :=
          hφ2.inc_eq _ hea'
        have h2 : (hVA.valid.toSBD.torso u.1).inc s =
            ((S.torsoHGraph u.1.1).inc (hex_e s hs).choose).image (fun lv => S.vGlob.getD lv 0) :=
          (congrArg (hVA.valid.toSBD.torso u.1).inc hch.2.symm).trans (hφ1.inc_eq _ hea)
        exact h1.trans (by
          rw [h2]
          have hinc_eq : (S'.torsoHGraph (inl u).1).inc (hex_e s hs).choose =
              (S.torsoHGraph u.1.1).inc (hex_e s hs).choose := by
            change (S'.torsoHGraph u.1.1).inc _ = _; rw [hth_eq]
          rw [hinc_eq]
          refine Finset.image_congr fun lv hlv => ?_
          have hlt_lv : lv < S.vNext := by
            rw [S.torsoHGraph_inc_of_mem hea] at hlv
            obtain ⟨h, hh, hhe⟩ := List.mem_map.mp (List.mem_toFinset.mp hea)
            exact (hV.arena_verts_lt _ (hhe ▸ (hV.arena_edge_of_half u.1 hu_deg h hh).1) lv hlv).1
          exact hR.vGlob_old lv hlt_lv)
    · right
      refine ⟨x.1, x.2, ?_⟩
      -- Build `HGraphIso (St.torsoHGraph x.1.1) (S'.torsoHGraph (inr x).1) (· + S.vNext) fE_arena`,
      -- then compose with `hVAt.torsoHGraph_iso` and `hVA'.torsoHGraph_iso`!
      have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
      have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
        have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h' => by
          have := (hVt.leaf_flag x.1).1.mp h'; wr_omega
        rcases h01 with h' | h' <;> wr_omega
      obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x.1.1 hltX x.1.2.2 hlX
      have hhe_eq : S'.nodeHalfEdges (inr x).1 = slots :=
        (validSLL_eq_slotWalk' (hdllX.toValidSLL.mono_cap (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
      have hdllSt := hVt.node_dll x.1.1 x.1.2.1 x.1.2.2
      -- Map each half-edge `hSt ∈ St.nodeHalfEdges x.1.1` to the corresponding half-edge in `S'.nodeHalfEdges (inr x).1`.
      have hhalf_fwd : ∀ hSt ∈ St.nodeHalfEdges x.1.1,
          ∃ h' ∈ S'.nodeHalfEdges (inr x).1,
            S'.hg.toHGraph.inc (S'.hTorsoE.getD h' 0) =
              (St.hg.toHGraph.inc (St.hTorsoE.getD hSt 0)).image (· + S.vNext) := by
        intro hSt hhSt
        have hact := (hdllSt.2.2.1 hSt).mp hhSt
        have hv := hVt.te_valid _ hact.1.1
        by_cases hint : isIntTE St (St.hEdge.getD hSt 0)
        · have htn := hR.te_new _ hact.1.1.2.1 hint
          rcases hact.1.2 with c | c
          · have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 :=
              (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
            refine ⟨2 * (S.teNext + countIntEdges St (St.hEdge.getD hSt 0)),
              by rw [hhe_eq, hiffX]; exact Or.inl ⟨_, hact.1.1.2.1, hint, Or.inl ⟨hx0, rfl⟩⟩, ?_⟩
            rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← c]
          · have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1 :=
              (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
            refine ⟨2 * (S.teNext + countIntEdges St (St.hEdge.getD hSt 0)) + 1,
              by rw [hhe_eq, hiffX]; exact Or.inl ⟨_, hact.1.1.2.1, hint, Or.inr ⟨hx1, rfl⟩⟩, ?_⟩
            rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← c]
        · wr_set l := St.hNode.getD (St.hOpp.getD hSt 0) 0
          have hl_info : isLeafNode St l := by
            rcases hact.1.2 with c | c
            · have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 :=
                (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
              have hl1 : l = St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 := by
                dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]
              have h01 := (hVt.leaf_flag ⟨l, lt_of_lt_of_le (hl1 ▸ hv.2.2.1) hVt.nodeNext_le, hl1 ▸ hv.2.2.2.1⟩).2
              dsimp only at h01
              have hne0 : St.nIsLeaf.getD l 0 ≠ 0 := fun h0 =>
                hint ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hx0 ▸ hlX, hl1 ▸ h0⟩
              exact ⟨hl1 ▸ hv.2.2.1, hl1 ▸ hv.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
            · have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1 :=
                (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
              have hl0 : l = St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 := by
                dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]
              have h01 := (hVt.leaf_flag ⟨l, lt_of_lt_of_le (hl0 ▸ hv.1) hVt.nodeNext_le, hl0 ▸ hv.2.1⟩).2
              dsimp only at h01
              have hne0 : St.nIsLeaf.getD l 0 ≠ 0 := fun h0 =>
                hint ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hl0 ▸ h0, hx1 ▸ hlX⟩
              exact ⟨hl0 ▸ hv.1, hl0 ▸ hv.2.1, by rcases h01 with h | h <;> wr_omega⟩
          have hlopp := leaf_opp_internal hVt hintEx hl_info
          have hopp_eq : St.nEdgeHead.getD l 0 = St.hOpp.getD hSt 0 := by
            have hl_cap : l < St.capN := lt_of_lt_of_le hl_info.1 hVt.nodeNext_le
            have hdllL := hVt.node_dll l hl_cap hl_info.2.1
            have hhead_mem : St.nEdgeHead.getD l 0 ∈ St.nodeHalfEdges l := by
              have h1 := hdllL.1.head_eq
              cases hs : St.nodeHalfEdges l with
              | nil => rw [hs] at h1; simp only [List.headD_nil] at h1; have := hlopp.1; wr_omega
              | cons a as => rw [hs] at h1; simp only [List.headD_cons] at h1; rw [h1]; exact List.mem_cons_self ..
            have hopp_mem : St.hOpp.getD hSt 0 ∈ St.nodeHalfEdges l := by
              refine (hdllL.2.2.1 _).mpr ⟨⟨?_, ?_⟩, rfl⟩
              · rcases hact.1.2 with c | c
                · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]; exact hact.1.1
                · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]; exact hact.1.1
              · rcases hact.1.2 with c | c
                · right; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]
                · left; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]
            have hdegL1 : (St.nodeHalfEdges l).length = 1 := by
              rw [hdllL.2.1, hVt.nDeg_eq_degree ⟨l, hl_cap, hl_info.2.1⟩]
              have hle1 := (hVt.leaf_flag ⟨l, hl_cap, hl_info.2.1⟩).1.mp hl_info.2.2
              have hpos : 1 ≤ St.activeTree.degree ⟨l, hl_cap, hl_info.2.1⟩ := by
                rw [← hVt.nDeg_eq_degree ⟨l, hl_cap, hl_info.2.1⟩, ← hdllL.2.1]
                exact List.length_pos_of_mem hhead_mem
              wr_omega
            cases hs : St.nodeHalfEdges l with
            | nil => rw [hs] at hdegL1; simp at hdegL1
            | cons a as =>
              rw [hs] at hdegL1 hhead_mem hopp_mem
              have has : as = [] := by simp only [List.length_cons, Nat.add_eq_right] at hdegL1; exact List.eq_nil_of_length_eq_zero hdegL1
              subst has; simp only [List.mem_singleton] at hhead_mem hopp_mem; rw [hhead_mem, hopp_mem]
          have hopp_opp : St.hOpp.getD (St.hOpp.getD hSt 0) 0 = hSt := by
            rcases hact.1.2 with c | c
            · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ← c]
            · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.1, ← c]
          have hrw := hR.rewired_leaf l hl_info.1 hl_info
          refine ⟨S.eToH.getD (St.nLeafEdge.getD l 0) 0,
            by rw [hhe_eq, hiffX]; exact Or.inr ⟨l, hl_info.1, hl_info, by rw [hopp_eq, hopp_opp, hact.2], rfl⟩,
            by rw [hrw.2.2.1, hrw.2.1, hopp_eq, hopp_opp]⟩
      -- Map each neighbor `y ∈ N_{St}(x)` directly to the corresponding neighbor `z' ∈ N_{S'}(inr x)`:
      -- `y` internal => `inr y`, `y` leaf => `inl (φ y)`!
      let mapNbr : St.ActiveNode → S'.ActiveNode := fun y =>
        if hy : 2 ≤ St.activeTree.degree y then inr ⟨y, hy⟩
        else inl ⟨(φ ⟨y, by wr_omega⟩).1, (φ ⟨y, by wr_omega⟩).2.ne.symm⟩
      have hmapNbr_inj : Set.InjOn mapNbr ((hVt.toSBD.torso x.1).edges : Set hVt.toSBD.ι) := by
        intro y₁ _ y₂ _ heq
        dsimp only [mapNbr] at heq
        split_ifs at heq with h1 h2 h2
        · have := hRepG.inr_inj heq; exact congrArg Subtype.val this
        · exact (hRepG.disj _ _ heq.symm).elim
        · exact (hRepG.disj _ _ heq).elim
        · have h1' : (φ ⟨y₁, by wr_omega⟩).1 = (φ ⟨y₂, by wr_omega⟩).1 :=
            congrArg (fun a : {u : S.ActiveNode // u ≠ tNode} => a.1) (hRepG.inl_inj heq)
          have h2' : φ ⟨y₁, by wr_omega⟩ = φ ⟨y₂, by wr_omega⟩ := Subtype.ext h1'
          exact congrArg Subtype.val (φ.injective h2')
      have hmapNbr_eq : (hV'.toSBD.torso (inr x)).edges =
          ((hVt.toSBD.torso x.1).edges).image mapNbr := by
        change S'.activeTree.neighborFinset (inr x) =
          (St.activeTree.neighborFinset x.1).image mapNbr
        ext z'
        simp only [mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hz'
          rcases hRepG.cover z' with ⟨u, rfl⟩ | ⟨y, rfl⟩
          · obtain ⟨hut, hlx⟩ := (hRepG.adj_cross u x).mp hz'.symm
            refine ⟨(φ.symm ⟨u.1, hut⟩).1, hlx.symm, ?_⟩
            dsimp only [mapNbr]
            have hnot2 : ¬ 2 ≤ St.activeTree.degree (φ.symm ⟨u.1, hut⟩).1 := by
              have := (φ.symm ⟨u.1, hut⟩).2; wr_omega
            rw [dite_eq_right hnot2]
            congr 1; apply Subtype.ext
            change (φ (φ.symm ⟨u.1, hut⟩)).1 = u.1
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨u.1, hut⟩)
          · refine ⟨y.1, (hRepG.adj_int x y).mp hz', ?_⟩
            dsimp only [mapNbr]; rw [dite_eq_left y.2]
        · rintro ⟨y, hxy, rfl⟩
          dsimp only [mapNbr]
          split_ifs with hy
          · exact (hRepG.adj_int x ⟨y, hy⟩).mpr hxy
          · refine ((hRepG.adj_cross ⟨(φ ⟨y, by wr_omega⟩).1, (φ ⟨y, by wr_omega⟩).2.ne.symm⟩ x).mpr
              ⟨(φ ⟨y, by wr_omega⟩).2, ?_⟩).symm
            have hsym : φ.symm ⟨(φ ⟨y, by wr_omega⟩).1, (φ ⟨y, by wr_omega⟩).2⟩ = ⟨y, by wr_omega⟩ :=
              φ.symm_apply_apply ⟨y, by wr_omega⟩
            rw [hsym]; exact hxy.symm
      -- Vertex map `fun lv => S.vGlob.getD lv 0` is injective on `(hVt.toSBD.torso x.1).verts`
      -- because `(hVt.toSBD.torso x.1).verts ⊆ (S.torsoHGraph t).verts = S.torsoVertSet t`!
      have hV_sub_t : (hVt.toSBD.torso x.1).verts ⊆ S.torsoVertSet t := by
        intro lv hlv
        obtain ⟨y, hy, hlvy⟩ := HGraph.mem_verts.mp hlv
        have hsub_St : hVt.toSBD.adh y x.1 ⊆ (S.torsoHGraph t).verts := fun v hv => by
          obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hv
          exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
        rw [← S.torsoHGraph_verts t]
        exact hsub_St hlvy
      have hinjV : Set.InjOn (fun lv => S.vGlob.getD lv 0) ((hVt.toSBD.torso x.1).verts : Set ℕ) :=
        fun a ha b hb hab => hV.arena_vGlob_inj tNode ht_deg a (hV_sub_t ha) b (hV_sub_t hb) hab
      refine ⟨fun lv => S.vGlob.getD lv 0, mapNbr, ⟨hinjV, hmapNbr_inj, hmapNbr_eq, fun y hy => ?_⟩⟩
      -- Show `hV'.toSBD.adh (mapNbr y) (inr x) = (hVt.toSBD.adh y x.1).image (fun lv => S.vGlob.getD lv 0)`.
      change hV'.toSBD.adh (mapNbr y) (inr x) = (hVt.toSBD.adh y x.1).image (fun lv => S.vGlob.getD lv 0)
      have hxy : St.activeTree.Adj x.1 y := hVt.toSBD.mem_nbr.mp hy
      have hxz' : S'.activeTree.Adj (inr x) (mapNbr y) := by
        have : mapNbr y ∈ (hV'.toSBD.torso (inr x)).edges := hmapNbr_eq ▸ mem_image_of_mem _ hy
        exact hV'.toSBD.mem_nbr.mp this
      -- Both adhesions are stored in `St.teAdhSlots` / `S'.teAdhSlots`!
      dsimp only [mapNbr] at hxz' ⊢
      split_ifs with hy2
      · -- Internal edge `(x.1, y)` of `St`: copied to `te' = S.teNext + countIntEdges St te`!
        have ⟨_, te, hte, hor⟩ := hxy
        have hv := hVt.te_valid te hte
        have hlY : St.nIsLeaf.getD y.1 0 = 0 := by
          have h01 := (hVt.leaf_flag y).2; have hne1 : St.nIsLeaf.getD y.1 0 ≠ 1 := fun h' => by
            have := (hVt.leaf_flag y).1.mp h'; wr_omega
          rcases h01 with h' | h' <;> wr_omega
        have hint : isIntTE St te := by
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hte.1, hte.2.1, hte.2.2, h1.symm ▸ hlX, h2.symm ▸ hlY⟩
          · exact ⟨hte.1, hte.2.1, hte.2.2, h1.symm ▸ hlY, h2.symm ▸ hlX⟩
        have htn := hR.te_new te hte.2.1 hint
        wr_set te' := S.teNext + countIntEdges St te
        have hte'_act : S'.isActiveTE te' :=
          ⟨by have := hV.teNext_pos; exact Nat.le_add_right_of_le this,
           by rw [hR.teNext_eq]; exact Nat.add_lt_add_left (countIntEdges_lt St hte.2.1 hint) S.teNext, htn.1⟩
        have hadh_S' := hVA'.adh_eq te' hte'_act
        have hadh_St := hVAt.adh_eq te hte
        obtain ⟨dstSlots, hsll', _, hmap_dst⟩ := htn.2.2.2.2.2.2.2.2.1
        have hslots_eq : S'.teAdhSlots te' = dstSlots :=
          (validSLL_eq_slotWalk' (hsll'.mono_cap hR.structV.adhNext_le) (le_refl _)).symm
        have hset_eq : ((S'.teAdhSlots te').map (fun a => S'.aVert.getD a 0)).toFinset =
            (((St.teAdhSlots te).map (fun a => St.aVert.getD a 0)).toFinset).image
              (fun lv => S.vGlob.getD lv 0) := by
          rw [hslots_eq, hmap_dst, List.toFinset_reverse]
          ext v; simp
        rw [hadh_S', hadh_St] at hset_eq
        rw [dite_eq_left hy2] at hxz'
        -- Match the endpoints of `te'` with `(inr x, inr ⟨y, hy2⟩)` and of `te` with `(x.1, y)`.
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_St : (⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩ : St.ActiveNode) = x.1 :=
            Subtype.ext h1
          have hv_St : (⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩ : St.ActiveNode) = y :=
            Subtype.ext h2
          have hu_S' : (⟨S'.hNode.getD (2 * te') 0, lt_of_lt_of_le (hV'.te_valid te' hte'_act).1 hV'.nodeNext_le,
              (hV'.te_valid te' hte'_act).2.1⟩ : S'.ActiveNode) = inr x :=
            Subtype.ext (by dsimp only [inr]; rw [htn.2.1, h1])
          have hv_S' : (⟨S'.hNode.getD (2 * te' + 1) 0, lt_of_lt_of_le (hV'.te_valid te' hte'_act).2.2.1 hV'.nodeNext_le,
              (hV'.te_valid te' hte'_act).2.2.2.1⟩ : S'.ActiveNode) = inr ⟨y, hy2⟩ :=
            Subtype.ext (by dsimp only [inr]; rw [htn.2.2.1, h2])
          rw [hu_S', hv_S', hu_St, hv_St] at hset_eq
          have hs1 : hV'.toSBD.adh (inr ⟨y, hy2⟩) (inr x) = hV'.toSBD.adh (inr x) (inr ⟨y, hy2⟩) :=
            hV'.toSBD.adh_symm hxz'
          have hs2 : hVt.toSBD.adh y x.1 = hVt.toSBD.adh x.1 y := hVt.toSBD.adh_symm hxy
          exact hs1.trans (hset_eq.trans (congrArg (image fun lv => S.vGlob.getD lv 0) hs2.symm))
        · have hu_St : (⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩ : St.ActiveNode) = y :=
            Subtype.ext h1
          have hv_St : (⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩ : St.ActiveNode) = x.1 :=
            Subtype.ext h2
          have hu_S' : (⟨S'.hNode.getD (2 * te') 0, lt_of_lt_of_le (hV'.te_valid te' hte'_act).1 hV'.nodeNext_le,
              (hV'.te_valid te' hte'_act).2.1⟩ : S'.ActiveNode) = inr ⟨y, hy2⟩ :=
            Subtype.ext (by dsimp only [inr]; rw [htn.2.1, h1])
          have hv_S' : (⟨S'.hNode.getD (2 * te' + 1) 0, lt_of_lt_of_le (hV'.te_valid te' hte'_act).2.2.1 hV'.nodeNext_le,
              (hV'.te_valid te' hte'_act).2.2.2.1⟩ : S'.ActiveNode) = inr x :=
            Subtype.ext (by dsimp only [inr]; rw [htn.2.2.1, h2])
          rw [hu_S', hv_S', hu_St, hv_St] at hset_eq
          exact hset_eq
      · -- Leaf `y` of `St`: `hV'.adh (inl (φ y)) (inr x) = hV.adh (φ y) tNode = ((S.torsoHGraph t).inc ea).image vGlob`
        -- and `hVt.adh y x = (S.torsoHGraph t).bd {ea} = (S.torsoHGraph t).inc ea` (since `S.torsoHGraph t` is normal)!
        have hylf : St.activeTree.degree y ≤ 1 :=
          Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => hy2 (by convert h)))
        let uN : {u : S.ActiveNode // u ≠ tNode} := ⟨(φ ⟨y, hylf⟩).1, (φ ⟨y, hylf⟩).2.ne.symm⟩
        have htu : S.activeTree.Adj tNode uN.1 := (φ ⟨y, hylf⟩).2
        have hsym : (φ.symm ⟨uN.1, htu⟩).1 = y := by
          have : φ ⟨y, hylf⟩ = ⟨uN.1, htu⟩ := Subtype.ext rfl
          rw [← this, Equiv.symm_apply_apply]
        have hside_rew : hV'.toSBD.edgeSide (inl uN) (inr x) = hV.toSBD.edgeSide uN.1 tNode := by
          ext e; rw [hmem_side_S', hmem_side_S]
          constructor
          · rintro ⟨z, ⟨hzb, hzlf⟩, hze⟩
            obtain ⟨w, rfl⟩ := hleaf_S'_is_inl z hzlf
            exact ⟨w.1, ⟨(hRepG.mem_treeBranch_rewire hV.isTree hisTree' htu (hsym.symm ▸ hxy.symm) w).mp hzb,
              (hleaf_inl w).mp hzlf⟩, (hleaf_edge_inl w).symm.trans hze⟩
          · rintro ⟨w, ⟨hwb, hwlf⟩, hwe⟩
            have hwne : w ≠ tNode := fun h => by
              rw [h] at hwlf
              have hlt : S.activeTree.degree tNode ≤ 1 := by convert hwlf
              have hge : 2 ≤ S.activeTree.degree tNode := ht_deg
              wr_omega
            exact ⟨inl ⟨w, hwne⟩,
              ⟨(hRepG.mem_treeBranch_rewire hV.isTree hisTree' htu (hsym.symm ▸ hxy.symm) ⟨w, hwne⟩).mpr hwb,
               (hleaf_inl ⟨w, hwne⟩).mpr hwlf⟩, (hleaf_edge_inl ⟨w, hwne⟩).trans hwe⟩
        have hadh_lhs : hV'.toSBD.adh (inl uN) (inr x) = hV.toSBD.adh uN.1 tNode := by
          unfold SuperbranchDecomp.adh; rw [hside_rew]
        have hea_mem : St.nLeafEdge.getD y.1 0 ∈ (S.torsoHGraph t).edges := hVt.leaf_mem y hylf
        have hnorm_t : (S.torsoHGraph t).IsNormal :=
          (S.torsoHGraph_iso_toSBD_torso hVA ht_deg).isNormal_iff.mp (hV.toSBD.torso_isNormal ht_deg)
        have hadh_rhs : hVt.toSBD.adh y x.1 = (S.torsoHGraph t).inc (St.nLeafEdge.getD y.1 0) := by
          unfold SuperbranchDecomp.adh
          rw [hVt.toSBD.edgeSide_leaf hylf hxy.symm]
          exact hnorm_t.bd_singleton hea_mem
        rw [hadh_lhs, hadh_rhs]
        have hφ_eq : uN.1 = arenaEdgeNbr hV tNode ht_deg (St.nLeafEdge.getD y.1 0) := hphi_nbr ⟨y, hylf⟩
        rw [hφ_eq, S.torsoHGraph_inc_of_mem hea_mem]
        exact (arena_inc_image_eq_adh hVA ht_deg hea_mem).symm

end MinorDecomp
