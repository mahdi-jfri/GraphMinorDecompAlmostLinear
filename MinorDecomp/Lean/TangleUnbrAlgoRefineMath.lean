module

public import MinorDecomp.Lean.SBDReplaceValid
public import MinorDecomp.Lean.TangleUnbrAlgoLoopInv
import MinorDecomp.Lean.SBDReplaceValidTree
import MinorDecomp.Lean.UpWL
import MinorDecomp.Lean.SmallAdhesionTwo
import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import MinorDecomp.Lean.Tangle
import MinorDecomp.Wram.FastArithHook

/-!
# Single-step refinement transfer for Korhonen's Main Lemma 4.5

This file proves the mathematical transfer lemmas across a single node replacement
`IsReplacedState S St S' t nodeMap` (Korhonen, Lemma 8.5) used in the proof of
**Korhonen, Main Lemma 4.5 (`the:highlevel:makektangleunbreakable`)**:

* `isReplacedState_transfer_mixedKWL_and_tangleUnbr`:
  Suppose `S` has all internal separations mixed-`k`-well-linked, every node has at most one
  neighbor `v` whose side `edgeSide v t` is not well-linked, and `St` is a valid superbranch
  decomposition of `S.torsoHGraph t` whose internal separations are doubly well-linked and whose
  internal torsos are `k`-tangle-unbreakable. Then in `S'`:
  1. Every internal separation of `S'` is mixed-`k`-well-linked (Korhonen,
     via Lemmas 6.3 and 6.7: `expandTorso_isWellLinked_of_mem` and `expandTorso_isKWellLinked_of_mem`).
  2. Every remaining unrefined node `u ≠ t` keeps the exact same incident `edgeSide`s (hence still
     has at most one non-well-linked neighbor!).
  3. Every internal torso of `S'` coming from `St` is `k`-tangle-unbreakable, and every untouched
     internal torso `u ≠ t` of `S'` is `k`-tangle-unbreakable whenever it was in `S`.
-/

@[expose] public section

open Finset

namespace MinorDecomp

/-! ## Helper: `IsTangleUnbreakable` transfers through edge + injective vertex maps -/

/-- `IsTangleUnbreakable k` transfers across an edge bijection `em` and injective incidence-preserving
vertex map `vm` (generalizing `HGraph.IsTangleUnbreakable.relabel` to allow vertex relabeling). -/
lemma connChipCopy_isTangleUnbreakable {V W E F : Type*}
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    {K : HGraph V E} {G : HGraph W F} {em : E → F} {vm : V → W} {k : ℕ}
    (hE : K.edges.image em = G.edges) (hei : Set.InjOn em K.edges)
    (hvi : Set.InjOn vm K.verts)
    (hinc : ∀ e ∈ K.edges, (K.inc e).image vm = G.inc (em e))
    (hK : K.IsTangleUnbreakable k) :
    G.IsTangleUnbreakable k := by
  classical
  -- Factor through `Kv` (same edges as `K`, vertex-mapped by `vm`), then apply `IsTangleUnbreakable.relabel`!
  let Kv : HGraph W E :=
    { edges := K.edges
      inc := fun e => if e ∈ K.edges then (K.inc e).image vm else ∅ }
  have hKv_inc : ∀ e ∈ K.edges, Kv.inc e = (K.inc e).image vm := fun e he => by
    simp only [Kv, ite_eq_left he]
  have hKv_lam : ∀ A ⊆ K.edges, Kv.lam A = K.lam A := by
    intro A hA
    have hbd := connChipCopy_bd_image (K := K) (G := Kv) (em := id) (vm := vm)
      (by simp [Kv]) (fun _ _ _ _ h => h) hvi (fun e he => (hKv_inc e he).symm) hA
    unfold HGraph.lam
    rw [Finset.image_id] at hbd
    rw [hbd, Finset.card_image_of_injOn (hvi.mono (K.bd_subset_verts A))]
  have hKv_unbr : Kv.IsTangleUnbreakable k := by
    intro A k₁ k₂ 𝒯₁ 𝒯₂ ⟨hA, ht₁, ht₂, hA₁, hA₂⟩
    have hpull : ∀ {k' : ℕ} {𝒯 : Set (Finset E)}, Kv.IsTangle k' 𝒯 → K.IsTangle k' 𝒯 := by
      intro k' 𝒯 ht
      refine ⟨ht.subset_edges, fun B hB => ?_, fun B hB hlam => ?_, ht.no_cover, ht.no_cosingleton⟩
      · rw [← hKv_lam B (ht.subset_edges hB)]; exact ht.order_lt hB
      · exact ht.orient hB (by rwa [hKv_lam B hB])
    have hdistK : K.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂ :=
      ⟨hA, hpull ht₁, hpull ht₂, hA₁, hA₂⟩
    rw [hKv_lam A hA]
    exact hK A k₁ k₂ 𝒯₁ 𝒯₂ hdistK
  refine HGraph.IsTangleUnbreakable.relabel (f := em) hei hE.symm (fun e he => ?_) hKv_unbr
  rw [hKv_inc e he, hinc e he]

/-! ## Helper: `SuperbranchDecomp` predicates for Main Lemma 4.5 -/

/-- Every internal separation of `S` is mixed-`k`-well-linked in `G`. -/
def SBDState.AllIntSepMixedKWL (G : HGraph ℕ ℕ) (S : SBDState) (hV : S.Valid G) (k : ℕ) : Prop :=
  ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
    2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
    G.IsMixedKWellLinked k (hV.toSBD.edgeSide x y)

/-- At node `t`, at most one neighbor `v` has `edgeSide v t` not well-linked in `G`. -/
def SBDState.AtMostOneNonWLNbr (G : HGraph ℕ ℕ) (S : SBDState) (hV : S.Valid G)
    (t : S.ActiveNode) : Prop :=
  ∀ v₁ v₂ : S.ActiveNode, S.activeTree.Adj t v₁ → S.activeTree.Adj t v₂ →
    ¬ G.IsWellLinked (hV.toSBD.edgeSide v₁ t) →
    ¬ G.IsWellLinked (hV.toSBD.edgeSide v₂ t) →
    v₁ = v₂

/-- Auxiliary: `edgeSide` characterization on `S.Valid` via `treeBranch`. -/
private lemma valid_mem_edgeSide_iff {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {s t : S.ActiveNode} {e : ℕ} :
    e ∈ hV.toSBD.edgeSide s t ↔
      ∃ w : S.ActiveNode, (w ∈ treeBranch S.activeTree t s ∧ S.activeTree.degree w ≤ 1) ∧
        S.nLeafEdge.getD w.1 0 = e := by
  have hmem := SuperbranchDecomp.mem_edgeSide hV.toSBD (s := s) (t := t) (e := e)
  constructor
  · intro h
    obtain ⟨he, hm⟩ := hmem.mp h
    let w := hV.toSBD.lmap.symm ⟨e, he⟩
    refine ⟨w.1, ⟨hm, w.2⟩, ?_⟩
    exact congrArg Subtype.val (hV.toSBD.lmap.apply_symm_apply ⟨e, he⟩)
  · rintro ⟨w, ⟨hm, hlf⟩, rfl⟩
    refine hmem.mpr ⟨hV.leaf_mem w hlf, ?_⟩
    have hEq : hV.toSBD.lmap.symm ⟨S.nLeafEdge.getD w.1 0, hV.leaf_mem w hlf⟩ = ⟨w, hlf⟩ :=
      hV.toSBD.lmap.symm_apply_apply ⟨w, hlf⟩
    rw [hEq]; exact hm

/-- Auxiliary: for a valid store `S` and internal node `t`, the stored torso `S.torsoHGraph t`
is isomorphic to `hV.toSBD.torso tN` via `arenaEdgeNbr` and `S.vGlob`, so `k`-tangle-unbreakability
of one is equivalent to `k`-tangle-unbreakability of the other. -/
lemma SBDState.torsoHGraph_isTangleUnbreakable_iff {G : HGraph ℕ ℕ} {S : SBDState}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {k : ℕ} :
    (S.torsoHGraph tN.1).IsTangleUnbreakable k ↔ (hVA.1.toSBD.torso tN).IsTangleUnbreakable k := by
  classical
  have hV := hVA.1
  wr_set f := arenaEdgeNbr hV tN ht
  have hE : (S.torsoHGraph tN.1).edges.image f = (hV.toSBD.torso tN).edges :=
    arenaEdgeNbr_image_all hV ht
  have hInj : Set.InjOn f (S.torsoHGraph tN.1).edges := arenaEdgeNbr_injOn hV ht
  have hVinj : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph tN.1).verts := by
    intro a ha b hb hab
    rw [SBDState.torsoHGraph_verts] at ha hb
    exact hV.arena_vGlob_inj tN ht a ha b hb hab
  have hInc : ∀ e ∈ (S.torsoHGraph tN.1).edges,
      ((S.torsoHGraph tN.1).inc e).image (fun v => S.vGlob.getD v 0) =
        (hV.toSBD.torso tN).inc (f e) := by
    intro e he
    have he' : e ∈ S.torsoEdgeSet tN.1 := he
    simp only [SBDState.torsoHGraph, ite_eq_left he']
    exact arena_inc_image_eq_adh hVA ht he'
  constructor
  · exact connChipCopy_isTangleUnbreakable hE hInj hVinj hInc
  · intro hT
    -- Inverse isomorphism from `hV.toSBD.torso tN` to `S.torsoHGraph tN.1`!
    have hE_inv : ∀ u ∈ (hV.toSBD.torso tN).edges, ∃ e ∈ (S.torsoHGraph tN.1).edges, f e = u := by
      intro u hu; rw [← hE] at hu; exact Finset.mem_image.mp hu
    let finv : hV.toSBD.ι → ℕ := fun u =>
      if hu : u ∈ (hV.toSBD.torso tN).edges then (hE_inv u hu).choose else 0
    have hV_surj : (S.torsoHGraph tN.1).verts.image (fun v => S.vGlob.getD v 0) =
        (hV.toSBD.torso tN).verts := by
      ext g; simp only [Finset.mem_image, HGraph.mem_verts]
      constructor
      · rintro ⟨lv, ⟨e, he, hlv⟩, rfl⟩
        exact ⟨f e, hE ▸ Finset.mem_image_of_mem f he, hInc e he ▸ Finset.mem_image_of_mem _ hlv⟩
      · rintro ⟨u, hu, hgu⟩
        obtain ⟨e, he, rfl⟩ := hE_inv u hu
        rw [← hInc e he] at hgu
        obtain ⟨lv, hlv, rfl⟩ := Finset.mem_image.mp hgu
        exact ⟨lv, ⟨e, he, hlv⟩, rfl⟩
    let vinv : ℕ → ℕ := fun g =>
      if hg : g ∈ (hV.toSBD.torso tN).verts then
        (Finset.mem_image.mp (hV_surj.symm ▸ hg)).choose
      else 0
    have hvinv_spec : ∀ g (hg : g ∈ (hV.toSBD.torso tN).verts),
        vinv g ∈ (S.torsoHGraph tN.1).verts ∧ S.vGlob.getD (vinv g) 0 = g := fun g hg => by
      dsimp only [vinv]
      rw [dite_eq_left hg]
      exact (Finset.mem_image.mp (hV_surj.symm ▸ hg)).choose_spec
    have hfinv_spec : ∀ u (hu : u ∈ (hV.toSBD.torso tN).edges),
        finv u ∈ (S.torsoHGraph tN.1).edges ∧ f (finv u) = u := fun u hu => by
      dsimp only [finv]
      rw [dite_eq_left hu]
      exact (hE_inv u hu).choose_spec
    have hE2 : (hV.toSBD.torso tN).edges.image finv = (S.torsoHGraph tN.1).edges := by
      ext e
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact (hfinv_spec u hu).1
      · intro he
        have hu : f e ∈ (hV.toSBD.torso tN).edges := hE ▸ Finset.mem_image_of_mem f he
        exact ⟨f e, hu, hInj (hfinv_spec _ hu).1 he (hfinv_spec _ hu).2⟩
    have hInj2 : Set.InjOn finv (hV.toSBD.torso tN).edges := by
      intro a ha b hb hab
      rw [← (hfinv_spec a ha).2, ← (hfinv_spec b hb).2, hab]
    have hVinj2 : Set.InjOn vinv (hV.toSBD.torso tN).verts := by
      intro a ha b hb hab
      rw [← (hvinv_spec a ha).2, ← (hvinv_spec b hb).2, hab]
    have hInc2 : ∀ u ∈ (hV.toSBD.torso tN).edges,
        ((hV.toSBD.torso tN).inc u).image vinv = (S.torsoHGraph tN.1).inc (finv u) := by
      intro u hu
      have hfu := hfinv_spec u hu
      have hinc_u : ((S.torsoHGraph tN.1).inc (finv u)).image (fun v => S.vGlob.getD v 0) =
          (hV.toSBD.torso tN).inc u := by
        have h1 := hInc (finv u) hfu.1
        rwa [hfu.2] at h1
      ext lv; simp only [Finset.mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgV : g ∈ (hV.toSBD.torso tN).verts := (hV.toSBD.torso tN).inc_subset_verts hu hg
        rw [← hinc_u] at hg
        obtain ⟨lv', hlv', heq⟩ := Finset.mem_image.mp hg
        have hlv'_V : lv' ∈ (S.torsoHGraph tN.1).verts := (S.torsoHGraph tN.1).inc_subset_verts hfu.1 hlv'
        have hv_eq := hVinj (hvinv_spec g hgV).1 hlv'_V ((hvinv_spec g hgV).2.trans heq.symm)
        rwa [hv_eq]
      · intro hlv
        have hlvV : lv ∈ (S.torsoHGraph tN.1).verts := (S.torsoHGraph tN.1).inc_subset_verts hfu.1 hlv
        have hg : S.vGlob.getD lv 0 ∈ (hV.toSBD.torso tN).inc u :=
          hinc_u ▸ Finset.mem_image_of_mem _ hlv
        have hgV : S.vGlob.getD lv 0 ∈ (hV.toSBD.torso tN).verts :=
          (hV.toSBD.torso tN).inc_subset_verts hu hg
        exact ⟨S.vGlob.getD lv 0, hg, hVinj (hvinv_spec _ hgV).1 hlvV (hvinv_spec _ hgV).2⟩
    exact connChipCopy_isTangleUnbreakable hE2 hInj2 hVinj2 hInc2 hT

/-! ## Main single-step replacement transfer theorem for Main Lemma 4.5 -/

set_option maxHeartbeats 800000 in
/-- **Single-step transfer across `IsReplacedState` (Korhonen, Main Lemma 4.5):**
Replacing internal node `t` of `S` by a doubly-well-linked, `k`-tangle-unbreakable decomposition `St`
of `S.torsoHGraph t`:
1. preserves `AllIntSepMixedKWL G _ k`,
2. preserves `AtMostOneNonWLNbr G _ u` for every surviving node `u ≠ t`,
3. makes every internal torso `inr x` from `St` `k`-tangle-unbreakable, and preserves
   `k`-tangle-unbreakability on every surviving internal torso `u ≠ t`! -/
theorem isReplacedState_transfer_main45 {G : HGraph ℕ ℕ} {S St S' : SBDState}
    {t k : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap)
    (hVA' : S'.ValidAdh G)
    (hMixS : S.AllIntSepMixedKWL G hVA.1 k)
    (hOneT : S.AtMostOneNonWLNbr G hVA.1 ⟨t, ht_cap, ht_act⟩)
    (hStDWL : St.AllIntSepDWL (S.torsoHGraph t) hVAt.1 (2 * k))
    (hStTU : ∀ x : St.ActiveNode, 2 ≤ St.activeTree.degree x →
      (hVAt.1.toSBD.torso x).IsTangleUnbreakable k) :
    let hV := hVA.1
    let hV' := hVA'.1
    S'.AllIntSepMixedKWL G hV' k ∧
    (∀ u : S.ActiveNode, u.1 ≠ t →
      ∀ u' : S'.ActiveNode, u'.1 = u.1 →
        S.AtMostOneNonWLNbr G hV u → S'.AtMostOneNonWLNbr G hV' u') ∧
    (∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
      (∃ u : S.ActiveNode, u.1 ≠ t ∧ u.1 = z.1 ∧ 2 ≤ S.activeTree.degree u ∧
        ((hV.toSBD.torso u).IsTangleUnbreakable k → (hV'.toSBD.torso z).IsTangleUnbreakable k)) ∨
      (hV'.toSBD.torso z).IsTangleUnbreakable k) := by
  classical
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hV' := hVA'.valid
  let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  have ht_deg' : 2 ≤ S.activeTree.degree tNode := ht_deg
  have ht_deg_sbd : 2 ≤ hV.toSBD.tree.degree tNode := by
    convert ht_deg' using 1
    exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree tNode) (Subsingleton.elim _ _)
  have ht_isLeaf0 : S.nIsLeaf.getD t 0 = 0 := by
    have h01 := (hV.leaf_flag tNode).2
    have hne1 : S.nIsLeaf.getD t 0 ≠ 1 := fun h => by
      have := (hV.leaf_flag tNode).1.mp h; wr_omega
    rcases h01 with h | h
    · exact h
    · exact (hne1 h).elim
  let inl : {u : S.ActiveNode // u ≠ tNode} → S'.ActiveNode := fun u =>
    have hlt : u.1.1 < S.nodeNext := hV.active_lt u.1.1 u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    ⟨u.1.1, hR.caps.1.symm ▸ u.1.2.1, (hR.node_old u.1.1 hlt hne).1.trans u.1.2.2⟩
  let inr : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x} → S'.ActiveNode := fun x =>
    have hlt : x.1.1 < St.nodeNext := hVt.active_lt x.1.1 x.1.2.1 x.1.2.2
    have hl0 : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2
      have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnm := hR.node_new x.1.1 hlt x.1.2.2 hl0
    have hclt := countIntNodes_lt_of_int St hlt ⟨x.1.2.2, hl0⟩
    ⟨nodeMap.getD x.1.1 0,
     lt_of_lt_of_le (by rw [hnm.1, hR.nodeNext_eq]; wr_omega) hR.structV.nodeNext_le,
     by rw [hnm.1]; exact hnm.2.1⟩
  have hphi_fwd : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 :=
    replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} →
      {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    fun ℓ => ⟨(hphi_fwd ℓ).choose, (hphi_fwd ℓ).choose_spec.1⟩
  have hphi_bij : Function.Bijective φ_to :=
    replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR
  let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃
      {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    Equiv.ofBijective φ_to hphi_bij
  have hRepG : IsReplacedGraph S.activeTree St.activeTree S'.activeTree tNode inl inr φ :=
    replacedValid_isReplacedGraph hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode},
      S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  -- Every leaf of `S'` is `inl w` for a leaf `w ≠ tNode` of `S` with the same `nLeafEdge`.
  have hleaf_inl : ∀ w : {u : S.ActiveNode // u ≠ tNode},
      S'.nLeafEdge.getD (inl w).1 0 = S.nLeafEdge.getD w.1.1 0 := fun w => by
    have hlt := hV.active_lt w.1.1 w.1.2.1 w.1.2.2
    have hne : w.1.1 ≠ t := fun h => w.2 (Subtype.ext h)
    exact (hR.node_old w.1.1 hlt hne).2.2.1
  have hdeg_inr_ge2 : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      2 ≤ S'.activeTree.degree (inr x) := by
    intro x
    have hlt := hVt.active_lt x.1.1 x.1.2.1 x.1.2.2
    have hl0 : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2
      have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnm := hR.node_new x.1.1 hlt x.1.2.2 hl0
    have hl0' : S'.nIsLeaf.getD (inr x).1 0 = 0 := by
      change S'.nIsLeaf.getD (nodeMap.getD x.1.1 0) 0 = 0
      rw [hnm.1]; exact hnm.2.2.1
    by_contra hlt2
    have h1 := (hV'.leaf_flag (inr x)).1.mpr (by wr_omega)
    wr_omega
  -- Key `edgeSide` identity 1: external edge `(inl a, inl b)`.
  have hedgeSide_ext : ∀ (a b : {u : S.ActiveNode // u ≠ tNode}),
      S.activeTree.Adj a.1 b.1 →
      hV'.toSBD.edgeSide (inl a) (inl b) = hV.toSBD.edgeSide a.1 b.1 := by
    intro a b hab
    ext e
    rw [valid_mem_edgeSide_iff hV', valid_mem_edgeSide_iff hV]
    constructor
    · rintro ⟨z, ⟨hz_br, hz_lf⟩, rfl⟩
      rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
      · have hwlf : S.activeTree.degree w.1 ≤ 1 := by rwa [← hdeg_inl w]
        exact ⟨w.1, ⟨(hRepG.mem_treeBranch_ext hV.isTree hV'.isTree hab.symm w).mp hz_br, hwlf⟩,
          (hleaf_inl w).symm⟩
      · exfalso; have := hdeg_inr_ge2 x; wr_omega
    · rintro ⟨w, ⟨hw_br, hw_lf⟩, rfl⟩
      have hne : w ≠ tNode := fun h => by rw [h] at hw_lf; wr_omega
      refine ⟨inl ⟨w, hne⟩, ⟨(hRepG.mem_treeBranch_ext hV.isTree hV'.isTree hab.symm ⟨w, hne⟩).mpr hw_br,
        by rw [hdeg_inl ⟨w, hne⟩]; exact hw_lf⟩, hleaf_inl ⟨w, hne⟩⟩
  -- Key `edgeSide` identity 2: rewired edge `(inl u, inr v)`.
  have hedgeSide_rewire : ∀ (u : {u : S.ActiveNode // u ≠ tNode}) (hu : S.activeTree.Adj tNode u.1)
      (v : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x}),
      St.activeTree.Adj (φ.symm ⟨u.1, hu⟩).1 v.1 →
      hV'.toSBD.edgeSide (inl u) (inr v) = hV.toSBD.edgeSide u.1 tNode := by
    intro u hu v huv
    ext e
    rw [valid_mem_edgeSide_iff hV', valid_mem_edgeSide_iff hV]
    constructor
    · rintro ⟨z, ⟨hz_br, hz_lf⟩, rfl⟩
      rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
      · have hwlf : S.activeTree.degree w.1 ≤ 1 := by rwa [← hdeg_inl w]
        exact ⟨w.1, ⟨(hRepG.mem_treeBranch_rewire hV.isTree hV'.isTree hu huv w).mp hz_br, hwlf⟩,
          (hleaf_inl w).symm⟩
      · exfalso; have := hdeg_inr_ge2 x; wr_omega
    · rintro ⟨w, ⟨hw_br, hw_lf⟩, rfl⟩
      have hne : w ≠ tNode := fun h => by rw [h] at hw_lf; wr_omega
      refine ⟨inl ⟨w, hne⟩, ⟨(hRepG.mem_treeBranch_rewire hV.isTree hV'.isTree hu huv ⟨w, hne⟩).mpr hw_br,
        by rw [hdeg_inl ⟨w, hne⟩]; exact hw_lf⟩, hleaf_inl ⟨w, hne⟩⟩
  -- Single canonical `mkCNbrs` definition so `hedgeSide_int`, `hCnbrs_dwl`, `hPart1`, and `hPart3`
  -- share the exact same `Finset.filter` instance (zero `whnf` unfolding!).
  let mkCNbrs : St.ActiveNode → St.ActiveNode → Finset S.ActiveNode := fun a b =>
    (S.activeTree.neighborFinset tNode).filter fun u =>
      ∃ hu : S.activeTree.Adj tNode u, (φ.symm ⟨u, hu⟩).1 ∈ treeBranch St.activeTree b a
  have hmem_mkCNbrs : ∀ (a b : St.ActiveNode) (u : S.ActiveNode),
      u ∈ mkCNbrs a b ↔ ∃ hu : S.activeTree.Adj tNode u, (φ.symm ⟨u, hu⟩).1 ∈ treeBranch St.activeTree b a := by
    intro a b u
    simp only [mkCNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  -- Key `edgeSide` identity 3: internal edge `(inr x, inr y)` of `St` expands the side of `(x, y)` in `St`!
  have hedgeSide_int : ∀ (x y : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x})
      (hxy : St.activeTree.Adj x.1 y.1),
      hV'.toSBD.edgeSide (inr x) (inr y) = hV.toSBD.expandTorso tNode (mkCNbrs x.1 y.1) := by
    intro x y hxy
    ext e
    unfold SuperbranchDecomp.expandTorso
    rw [valid_mem_edgeSide_iff hV', Finset.mem_biUnion]
    constructor
    · rintro ⟨z, ⟨hz_br, hz_lf⟩, rfl⟩
      rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x', rfl⟩
      · have hwlf : S.activeTree.degree w.1 ≤ 1 := by rwa [← hdeg_inl w]
        have heG : S.nLeafEdge.getD w.1.1 0 ∈ G.edges := hV.leaf_mem w.1 hwlf
        have hpart := hV.toSBD.biUnion_edgeSide_eq_edges (t := tNode) ht_deg_sbd
        have he_in := hpart.symm ▸ heG
        obtain ⟨u, hu_nbr, he_u⟩ := Finset.mem_biUnion.mp he_in
        have hu_adj : S.activeTree.Adj tNode u := (SimpleGraph.mem_neighborFinset ..).mp hu_nbr
        have hu_ne : u ≠ tNode := hu_adj.ne.symm
        obtain ⟨w', ⟨hw'_br, hw'_lf⟩, hw'_eq⟩ := (valid_mem_edgeSide_iff hV).mp he_u
        have hww' : w' = w.1 := hV.leaf_inj w' w.1 hw'_lf hwlf hw'_eq
        subst hww'
        have hphi_br := (hRepG.mem_treeBranch_int hV.isTree hVt.isTree hV'.isTree hxy.symm
          (u := ⟨u, hu_ne⟩) hu_adj hw'_br).mp hz_br
        have hu_in_C : u ∈ mkCNbrs x.1 y.1 := (hmem_mkCNbrs x.1 y.1 u).mpr ⟨hu_adj, hphi_br⟩
        refine ⟨u, Finset.mem_inter.mpr ⟨hu_in_C, hu_nbr⟩, ?_⟩
        rw [hleaf_inl w]; exact he_u
      · exfalso; have := hdeg_inr_ge2 x'; wr_omega
    · rintro ⟨u, hu_mem, he_u⟩
      obtain ⟨hu_adj, hphi_br⟩ := (hmem_mkCNbrs x.1 y.1 u).mp (Finset.mem_inter.mp hu_mem).1
      obtain ⟨w, ⟨hw_br, hw_lf⟩, rfl⟩ := (valid_mem_edgeSide_iff hV).mp he_u
      have hw_ne : w ≠ tNode := fun h => by rw [h] at hw_lf; wr_omega
      have hu_ne : u ≠ tNode := hu_adj.ne.symm
      refine ⟨inl ⟨w, hw_ne⟩, ⟨(hRepG.mem_treeBranch_int hV.isTree hVt.isTree hV'.isTree hxy.symm
        (u := ⟨u, hu_ne⟩) hu_adj hw_br).mpr hphi_br, by rw [hdeg_inl ⟨w, hw_ne⟩]; exact hw_lf⟩,
        hleaf_inl ⟨w, hw_ne⟩⟩
  -- Relate `mkCNbrs x.1 y.1` of `(x, y)` in `St` to `hVt.toSBD.edgeSide x.1 y.1` via `arenaEdgeNbr`!
  have hCnbrs_img : ∀ (a b : St.ActiveNode),
      (hVt.toSBD.edgeSide a b).image (arenaEdgeNbr hV tNode ht_deg) = mkCNbrs a b := by
    intro a b
    wr_set f := arenaEdgeNbr hV tNode ht_deg
    ext u
    rw [Finset.mem_image, hmem_mkCNbrs]
    constructor
    · rintro ⟨e, he_side, rfl⟩
      have he_sub : e ∈ S.torsoEdgeSet t := hVt.toSBD.edgeSide_subset a b he_side
      have hu_adj : S.activeTree.Adj tNode (f e) := arenaEdgeNbr_adj hV ht_deg he_sub
      obtain ⟨ℓ, ⟨hℓ_br, hℓ_lf⟩, hℓ_eq⟩ := (valid_mem_edgeSide_iff hVt).mp he_side
      have hphi_ℓ : (φ ⟨ℓ, hℓ_lf⟩).1 = f e := by
        have hspec : (φ_to ⟨ℓ, hℓ_lf⟩).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD e 0) 0) 0 := by
          rw [← hℓ_eq]; exact (hphi_fwd ⟨ℓ, hℓ_lf⟩).choose_spec.2
        have hf_val : (f e).1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD e 0) 0) 0 :=
          arenaEdgeNbr_val hV ht_deg he_sub
        exact Subtype.ext (hspec.trans hf_val.symm)
      have hsymm_eq : φ.symm ⟨f e, hu_adj⟩ = ⟨ℓ, hℓ_lf⟩ := by
        apply φ.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hphi_ℓ.symm
      exact ⟨hu_adj, by rw [hsymm_eq]; exact hℓ_br⟩
    · rintro ⟨hu_adj, hbr⟩
      let ℓ := φ.symm ⟨u, hu_adj⟩
      let e := St.nLeafEdge.getD ℓ.1.1 0
      have he_side : e ∈ hVt.toSBD.edgeSide a b :=
        (valid_mem_edgeSide_iff hVt).mpr ⟨ℓ.1, ⟨hbr, ℓ.2⟩, rfl⟩
      have he_sub : e ∈ S.torsoEdgeSet t := hVt.toSBD.edgeSide_subset a b he_side
      have hfe : f e = u := by
        have hspec : (φ_to ℓ).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD e 0) 0) 0 :=
          (hphi_fwd ℓ).choose_spec.2
        have hf_val : (f e).1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD e 0) 0) 0 :=
          arenaEdgeNbr_val hV ht_deg he_sub
        have hphi_u : (φ ℓ).1 = u := congrArg Subtype.val (Equiv.apply_symm_apply φ ⟨u, hu_adj⟩)
        exact Subtype.ext (hf_val.trans (hspec.symm.trans (congrArg Subtype.val hphi_u)))
      exact ⟨e, he_side, hfe⟩
  have hCnbrs_dwl : ∀ (x y : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x})
      (hxy : St.activeTree.Adj x.1 y.1),
      mkCNbrs x.1 y.1 ⊆ (hV.toSBD.torso tNode).edges ∧ (hV.toSBD.torso tNode).IsDoublyWellLinked (mkCNbrs x.1 y.1) := by
    intro x y hxy
    have hsub : mkCNbrs x.1 y.1 ⊆ (hV.toSBD.torso tNode).edges := Finset.filter_subset _ _
    refine ⟨hsub, ?_⟩
    wr_set f := arenaEdgeNbr hV tNode ht_deg
    have hE_t : (S.torsoHGraph t).edges.image f = (hV.toSBD.torso tNode).edges :=
      arenaEdgeNbr_image_all hV ht_deg
    have hInj_t : Set.InjOn f (S.torsoHGraph t).edges := arenaEdgeNbr_injOn hV ht_deg
    have hV_t : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph t).verts :=
      hV.vGlob_injOn_torsoHGraph ht_cap ht_act ht_isLeaf0
    have hInc_t : ∀ e ∈ (S.torsoHGraph t).edges,
        ((S.torsoHGraph t).inc e).image (fun v => S.vGlob.getD v 0) =
          (hV.toSBD.torso tNode).inc (f e) := by
      intro e he
      have he' : e ∈ S.torsoEdgeSet t := he
      simp only [SBDState.torsoHGraph, ite_eq_left he']
      exact arena_inc_image_eq_adh hVA ht_deg he'
    have hside_dwl : (S.torsoHGraph t).IsDoublyWellLinked (hVt.toSBD.edgeSide x.1 y.1) :=
      (hStDWL x.1 y.1 hxy x.2 y.2).2
    rw [← hCnbrs_img x.1 y.1]
    exact (connChipCopy_isDoublyWellLinked_iff hE_t hInj_t hV_t hInc_t
      (hVt.toSBD.edgeSide_subset x.1 y.1)).mp hside_dwl
  -- Every neighbor `u` of `tNode` has `G.IsKBetterLinked k (hV.toSBD.edgeSide u tNode)`.
  have hnbr_kbl : ∀ u ∈ hV.toSBD.tree.neighborFinset tNode,
      G.IsKBetterLinked k (hV.toSBD.edgeSide u tNode) := by
    intro u hu
    have hadj : S.activeTree.Adj tNode u := (SimpleGraph.mem_neighborFinset ..).mp hu
    by_cases hdegU : 2 ≤ S.activeTree.degree u
    · exact (hMixS u tNode hadj.symm hdegU ht_deg).isKBetterLinked_left
    · have hlf : hV.toSBD.tree.degree u ≤ 1 := by
        convert (show S.activeTree.degree u ≤ 1 by wr_omega) using 1
        exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree u) (Subsingleton.elim _ _)
      rw [hV.toSBD.edgeSide_leaf hlf hadj.symm]
      exact (G.isWellLinked_singleton _).isKBetterLinked k
  -- Part 1: `S'.AllIntSepMixedKWL G hV' k`.
  have hPart1 : S'.AllIntSepMixedKWL G hV' k := by
    intro a b hab ha hb
    rcases hRepG.cover a with ⟨u₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
    rcases hRepG.cover b with ⟨u₂, rfl⟩ | ⟨x₂, rfl⟩
    · -- Both external: `edgeSide` unchanged from `S`!
      have hadjS : S.activeTree.Adj u₁.1 u₂.1 := (hRepG.adj_ext u₁ u₂).mp hab
      rw [hedgeSide_ext u₁ u₂ hadjS]
      exact hMixS u₁.1 u₂.1 hadjS (by rwa [← hdeg_inl u₁]) (by rwa [← hdeg_inl u₂])
    · -- Rewired `(inl u₁, inr x₂)`: `edgeSide` equals `edgeSide u₁ tNode` in `S`!
      obtain ⟨hu₁, hx₂⟩ := (hRepG.adj_cross u₁ x₂).mp hab
      rw [hedgeSide_rewire u₁ hu₁ x₂ hx₂]
      exact hMixS u₁.1 tNode hu₁.symm (by rwa [← hdeg_inl u₁]) ht_deg
    · -- Rewired `(inr x₁, inl u₂)`: symmetric to above!
      obtain ⟨hu₂, hx₁⟩ := (hRepG.adj_cross u₂ x₁).mp hab.symm
      rw [hV'.toSBD.edgeSide_symm hab.symm, hedgeSide_rewire u₂ hu₂ x₁ hx₁]
      exact (hMixS u₂.1 tNode hu₂.symm (by rwa [← hdeg_inl u₂]) ht_deg).symm
        (hV.toSBD.edgeSide_subset _ _)
    · -- Internal edge `(inr x₁, inr x₂)` of `St`!
      have hxy : St.activeTree.Adj x₁.1 x₂.1 := (hRepG.adj_int x₁ x₂).mp hab
      wr_set C_nbrs := mkCNbrs x₁.1 x₂.1
      obtain ⟨hC_sub, hC_dwl⟩ := hCnbrs_dwl x₁ x₂ hxy
      rw [hedgeSide_int x₁ x₂ hxy]
      -- At most one neighbor of `tNode` is non-well-linked, so either `C_nbrs` avoids it or `compl C_nbrs` avoids it!
      by_cases hex : ∃ v ∈ C_nbrs, ¬ G.IsWellLinked (hV.toSBD.edgeSide v tNode)
      · obtain ⟨v, hvC, hvNotWL⟩ := hex
        have hv_adj : S.activeTree.Adj tNode v :=
          (SimpleGraph.mem_neighborFinset ..).mp (hC_sub hvC)
        -- Every `u ∈ compl C_nbrs` is `≠ v`, hence IS well-linked!
        have hCompl_wl : ∀ u ∈ (hV.toSBD.torso tNode).compl C_nbrs,
            G.IsWellLinked (hV.toSBD.edgeSide u tNode) := by
          intro u hu
          have hu_mem := HGraph.mem_compl.mp hu
          have hu_adj : S.activeTree.Adj tNode u := (SimpleGraph.mem_neighborFinset ..).mp hu_mem.1
          by_contra hnot
          have heq := hOneT u v hu_adj hv_adj hnot hvNotWL
          exact hu_mem.2 (heq ▸ hvC)
        right
        refine ⟨?_, ?_⟩
        · rw [← hV.toSBD.expandTorso_compl ht_deg hC_sub]
          exact SuperbranchDecomp.expandTorso_isWellLinked_of_mem hV.toSBD ht_deg
            ((hV.toSBD.torso tNode).compl_subset C_nbrs) hCompl_wl hC_dwl.2
        · exact SuperbranchDecomp.expandTorso_isKWellLinked_of_mem hV.toSBD ht_deg hC_sub
            (fun u hu => hnbr_kbl u (hC_sub hu))
            (hC_dwl.1.isKWellLinked k)
      · push Not at hex
        left
        refine ⟨?_, ?_⟩
        · exact SuperbranchDecomp.expandTorso_isWellLinked_of_mem hV.toSBD ht_deg hC_sub hex hC_dwl.1
        · rw [← hV.toSBD.expandTorso_compl ht_deg hC_sub]
          exact SuperbranchDecomp.expandTorso_isKWellLinked_of_mem hV.toSBD ht_deg
            ((hV.toSBD.torso tNode).compl_subset C_nbrs)
            (fun u hu => hnbr_kbl u ((hV.toSBD.torso tNode).compl_subset C_nbrs hu))
            (hC_dwl.2.isKWellLinked k)
  -- Part 2: every surviving node `u ≠ t` keeps `AtMostOneNonWLNbr`.
  have hPart2 : ∀ u : S.ActiveNode, u.1 ≠ t →
      ∀ u' : S'.ActiveNode, u'.1 = u.1 →
        S.AtMostOneNonWLNbr G hV u → S'.AtMostOneNonWLNbr G hV' u' := by
    intro u hne u' hu' hOneU v₁' v₂' hv₁' hv₂' hn₁ hn₂
    have hu_ne : u ≠ tNode := fun h => hne (congrArg Subtype.val h)
    have hu'_eq : u' = inl ⟨u, hu_ne⟩ := Subtype.ext hu'
    subst hu'_eq
    -- Map any neighbor `z` of `inl ⟨u, hu_ne⟩` to a neighbor `proj z` of `u` with identical `edgeSide`.
    have hside_nbr : ∀ z : S'.ActiveNode, S'.activeTree.Adj (inl ⟨u, hu_ne⟩) z →
        ∃ v : S.ActiveNode, S.activeTree.Adj u v ∧
          hV'.toSBD.edgeSide z (inl ⟨u, hu_ne⟩) = hV.toSBD.edgeSide v u ∧
          (∀ w : {w : S.ActiveNode // w ≠ tNode}, z = inl w → v = w.1) ∧
          (∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x}, z = inr x → v = tNode) := by
      intro z hz
      rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
      · have hadj := (hRepG.adj_ext ⟨u, hu_ne⟩ w).mp hz
        exact ⟨w.1, hadj, hedgeSide_ext w ⟨u, hu_ne⟩ hadj.symm,
          fun w' hw' => congrArg Subtype.val (hRepG.inl_inj hw'),
          fun x' hx' => (hRepG.disj w x' hx').elim⟩
      · obtain ⟨hu_t, hx⟩ := (hRepG.adj_cross ⟨u, hu_ne⟩ x).mp hz
        refine ⟨tNode, hu_t.symm, ?_,
          fun w' hw' => (hRepG.disj w' x hw'.symm).elim, fun _ _ => rfl⟩
        have h1 : hV'.toSBD.edgeSide (inr x) (inl ⟨u, hu_ne⟩) =
            G.compl (hV'.toSBD.edgeSide (inl ⟨u, hu_ne⟩) (inr x)) :=
          hV'.toSBD.edgeSide_symm (s := inl ⟨u, hu_ne⟩) (t := inr x) hz
        have h2 : hV.toSBD.edgeSide tNode u = G.compl (hV.toSBD.edgeSide u tNode) :=
          hV.toSBD.edgeSide_symm (s := u) (t := tNode) hu_t.symm
        rw [h1, hedgeSide_rewire ⟨u, hu_ne⟩ hu_t x hx, h2]
    obtain ⟨v₁, hv₁_adj, hv₁_side, hv₁_inl, hv₁_inr⟩ := hside_nbr v₁' hv₁'
    obtain ⟨v₂, hv₂_adj, hv₂_side, hv₂_inl, hv₂_inr⟩ := hside_nbr v₂' hv₂'
    have hv_eq : v₁ = v₂ := hOneU v₁ v₂ hv₁_adj hv₂_adj (hv₁_side ▸ hn₁) (hv₂_side ▸ hn₂)
    rcases hRepG.cover v₁' with ⟨w₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
    rcases hRepG.cover v₂' with ⟨w₂, rfl⟩ | ⟨x₂, rfl⟩
    · have h1 := hv₁_inl w₁ rfl; have h2 := hv₂_inl w₂ rfl
      exact congrArg inl (Subtype.ext (h1.symm.trans (hv_eq.trans h2)))
    · exfalso; rw [hv₁_inl w₁ rfl, hv₂_inr x₂ rfl] at hv_eq; exact w₁.2 hv_eq
    · exfalso; rw [hv₁_inr x₁ rfl, hv₂_inl w₂ rfl] at hv_eq; exact w₂.2 hv_eq.symm
    · -- Both `inr x₁` and `inr x₂` are adjacent to `inl ⟨u, hu_ne⟩`, so both adjacent to leaf `φ⁻¹ u` of degree 1!
      obtain ⟨hu_t, hx₁⟩ := (hRepG.adj_cross ⟨u, hu_ne⟩ x₁).mp hv₁'
      obtain ⟨_, hx₂⟩ := (hRepG.adj_cross ⟨u, hu_ne⟩ x₂).mp hv₂'
      have hdeg1 := (φ.symm ⟨u, hu_t⟩).2
      apply congrArg inr; apply Subtype.ext
      by_contra hne_x
      have hsub : ({x₁.1, x₂.1} : Finset St.ActiveNode) ⊆ St.activeTree.neighborFinset (φ.symm ⟨u, hu_t⟩).1 := by
        intro y hy; rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hx₁
        · rw [Finset.mem_singleton.mp hy']; exact hx₂
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne_x, SimpleGraph.card_neighborFinset_eq_degree] at hle; wr_omega
  -- Part 3: torso `k`-tangle-unbreakability transfer!
  have hPart3 : ∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
      (∃ u : S.ActiveNode, u.1 ≠ t ∧ u.1 = z.1 ∧ 2 ≤ S.activeTree.degree u ∧
        ((hV.toSBD.torso u).IsTangleUnbreakable k → (hV'.toSBD.torso z).IsTangleUnbreakable k)) ∨
      (hV'.toSBD.torso z).IsTangleUnbreakable k := by
    intro z hz
    rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
    · left
      have hu_deg : 2 ≤ S.activeTree.degree u.1 := by rwa [← hdeg_inl u]
      have hu_ne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
      refine ⟨u.1, hu_ne, rfl, hu_deg, fun hTU => ?_⟩
      -- `S'.torsoHGraph u.1.1 = S.torsoHGraph u.1.1` by `isReplacedState_other_torsoHGraph_eq`!
      have heqG := isReplacedState_other_torsoHGraph_eq hV ht_cap ht_act ht_deg hVt hR
        u.1.2.1 u.1.2.2 hu_ne hu_deg
      rw [← SBDState.torsoHGraph_isTangleUnbreakable_iff hVA' hz]
      change (S'.torsoHGraph u.1.1).IsTangleUnbreakable k
      rw [heqG]
      exact (SBDState.torsoHGraph_isTangleUnbreakable_iff hVA hu_deg).mpr hTU
    · right
      -- Show `hV'.toSBD.torso (inr x)` is isomorphic to `hVt.toSBD.torso x.1` via `S.vGlob`!
      have hxTU : (hVt.toSBD.torso x.1).IsTangleUnbreakable k := hStTU x.1 x.2
      -- Map each neighbor `y` of `x.1` in `St` to its counterpart in `S'` (`inr y` or `inl (φ y)`),
      -- branching on `St.nIsLeaf.getD y.1 0 = 0` to avoid any `Fintype` instance mismatch.
      have hSt_leaf_iff : ∀ y : St.ActiveNode, St.nIsLeaf.getD y.1 0 = 0 ↔ 2 ≤ St.activeTree.degree y := fun y => by
        have hdeg_eq : St.activeTree.degree y = @SimpleGraph.degree St.ActiveNode St.activeTree y _ :=
          congrArg (@SimpleGraph.degree St.ActiveNode St.activeTree y) (Subsingleton.elim _ _)
        constructor
        · intro h0
          by_contra hlt
          have h1 := (hVt.leaf_flag y).1.mpr (by rw [← hdeg_eq]; wr_omega)
          wr_omega
        · intro h2
          have hne1 : St.nIsLeaf.getD y.1 0 ≠ 1 := fun h => by
            have hle := (hVt.leaf_flag y).1.mp h
            rw [← hdeg_eq] at hle; wr_omega
          rcases (hVt.leaf_flag y).2 with h | h
          · exact h
          · exact (hne1 h).elim
      have hSt_leaf_deg : ∀ y : St.ActiveNode, St.nIsLeaf.getD y.1 0 ≠ 0 → St.activeTree.degree y ≤ 1 := fun y hne0 => by
        have h1 : St.nIsLeaf.getD y.1 0 = 1 := by
          rcases (hVt.leaf_flag y).2 with h | h
          · exact (hne0 h).elim
          · exact h
        have hle := (hVt.leaf_flag y).1.mp h1
        have hdeg_eq : St.activeTree.degree y = @SimpleGraph.degree St.ActiveNode St.activeTree y _ :=
          congrArg (@SimpleGraph.degree St.ActiveNode St.activeTree y) (Subsingleton.elim _ _)
        rw [hdeg_eq]; exact hle
      let em : hVt.toSBD.ι → hV'.toSBD.ι := fun y =>
        if hy : St.nIsLeaf.getD y.1 0 = 0 then inr ⟨y, (hSt_leaf_iff y).mp hy⟩
        else inl ⟨(φ ⟨y, hSt_leaf_deg y hy⟩).1, (φ ⟨y, hSt_leaf_deg y hy⟩).2.ne.symm⟩
      have hem_pos : ∀ (y : hVt.toSBD.ι) (hy : St.nIsLeaf.getD y.1 0 = 0),
          em y = inr ⟨y, (hSt_leaf_iff y).mp hy⟩ := fun y hy => by
        dsimp only [em]; exact dite_eq_left hy
      have hem_neg : ∀ (y : hVt.toSBD.ι) (hy : St.nIsLeaf.getD y.1 0 ≠ 0),
          em y = inl ⟨(φ ⟨y, hSt_leaf_deg y hy⟩).1, (φ ⟨y, hSt_leaf_deg y hy⟩).2.ne.symm⟩ := fun y hy => by
        dsimp only [em]; exact dite_eq_right hy
      have hE_im : (hVt.toSBD.torso x.1).edges.image em = (hV'.toSBD.torso (inr x)).edges := by
        ext w
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy_mem, rfl⟩
          have hxy : St.activeTree.Adj x.1 y := (SimpleGraph.mem_neighborFinset ..).mp hy_mem
          refine (SimpleGraph.mem_neighborFinset ..).mpr ?_
          by_cases hy : St.nIsLeaf.getD y.1 0 = 0
          · rw [hem_pos y hy]
            exact (hRepG.adj_int x ⟨y, (hSt_leaf_iff y).mp hy⟩).mpr hxy
          · rw [hem_neg y hy]
            have hlf : St.activeTree.degree y ≤ 1 := hSt_leaf_deg y hy
            have hsymm : φ.symm (φ ⟨y, hlf⟩) = ⟨y, hlf⟩ := Equiv.symm_apply_apply φ _
            exact ((hRepG.adj_cross ⟨(φ ⟨y, hlf⟩).1, (φ ⟨y, hlf⟩).2.ne.symm⟩ x).mpr
              ⟨(φ ⟨y, hlf⟩).2, by rw [hsymm]; exact hxy.symm⟩).symm
        · intro hxw_mem
          have hxw : S'.activeTree.Adj (inr x) w := (SimpleGraph.mem_neighborFinset ..).mp hxw_mem
          rcases hRepG.cover w with ⟨u, rfl⟩ | ⟨y, rfl⟩
          · obtain ⟨hu_t, hux⟩ := (hRepG.adj_cross u x).mp hxw.symm
            let ℓ := φ.symm ⟨u.1, hu_t⟩
            have hnot0 : St.nIsLeaf.getD ℓ.1.1 0 ≠ 0 := fun h0 => by
              have := (hSt_leaf_iff ℓ.1).mp h0; have := ℓ.2; wr_omega
            refine ⟨ℓ.1, (SimpleGraph.mem_neighborFinset ..).mpr hux.symm, ?_⟩
            rw [hem_neg ℓ.1 hnot0]
            apply congrArg inl; apply Subtype.ext
            exact congrArg (fun z => z.1) (Equiv.apply_symm_apply φ ⟨u.1, hu_t⟩)
          · have hy0 : St.nIsLeaf.getD y.1.1 0 = 0 := (hSt_leaf_iff y.1).mpr y.2
            refine ⟨y.1, (SimpleGraph.mem_neighborFinset ..).mpr ((hRepG.adj_int x y).mp hxw), ?_⟩
            rw [hem_pos y.1 hy0]
      have hInj_em : Set.InjOn em (hVt.toSBD.torso x.1).edges := by
        intro a ha b hb hab
        by_cases ha0 : St.nIsLeaf.getD a.1 0 = 0 <;> by_cases hb0 : St.nIsLeaf.getD b.1 0 = 0
        · rw [hem_pos a ha0, hem_pos b hb0] at hab
          exact congrArg Subtype.val (hRepG.inr_inj hab)
        · rw [hem_pos a ha0, hem_neg b hb0] at hab
          exact (hRepG.disj _ _ hab.symm).elim
        · rw [hem_neg a ha0, hem_pos b hb0] at hab
          exact (hRepG.disj _ _ hab).elim
        · rw [hem_neg a ha0, hem_neg b hb0] at hab
          have h1 := hRepG.inl_inj hab
          have h2 : (φ ⟨a, hSt_leaf_deg a ha0⟩).1 = (φ ⟨b, hSt_leaf_deg b hb0⟩).1 :=
            congrArg (fun z => z.1) h1
          exact congrArg Subtype.val (φ.injective (Subtype.ext h2))
      -- Vertex map `vm : ℕ → ℕ := fun lv => S.vGlob.getD lv 0` is injective on `(hVt.toSBD.torso x.1).verts ⊆ (S.torsoHGraph t).verts`!
      have hVerts_sub : (hVt.toSBD.torso x.1).verts ⊆ (S.torsoHGraph t).verts := by
        intro lv hlv
        obtain ⟨y, hy, hlv_y⟩ := HGraph.mem_verts.mp hlv
        have hsub_bag : hVt.toSBD.adh y x.1 ⊆ (S.torsoHGraph t).verts := fun v hv => by
          have h1 := (Finset.mem_inter.mp hv).1
          exact (S.torsoHGraph t).edgeVerts_subset_verts Finset.inter_subset_right h1
        exact hsub_bag hlv_y
      have hVinj_vm : Set.InjOn (fun lv => S.vGlob.getD lv 0) (hVt.toSBD.torso x.1).verts :=
        (hV.vGlob_injOn_torsoHGraph ht_cap ht_act ht_isLeaf0).mono hVerts_sub
      -- Incidence preservation: `((hVt.toSBD.torso x.1).inc y).image S.vGlob = (hV'.toSBD.torso (inr x)).inc (em y)`!
      have hInc_em : ∀ y ∈ (hVt.toSBD.torso x.1).edges,
          ((hVt.toSBD.torso x.1).inc y).image (fun lv => S.vGlob.getD lv 0) =
            (hV'.toSBD.torso (inr x)).inc (em y) := by
        intro y hy
        have hxy : St.activeTree.Adj x.1 y := (SimpleGraph.mem_neighborFinset ..).mp hy
        change (hVt.toSBD.adh y x.1).image (fun lv => S.vGlob.getD lv 0) = hV'.toSBD.adh (em y) (inr x)
        by_cases hy0 : St.nIsLeaf.getD y.1 0 = 0
        · -- Internal neighbor `y` of `x.1` in `St`
          have hy2 : 2 ≤ St.activeTree.degree y := (hSt_leaf_iff y).mp hy0
          rw [hem_pos y hy0]
          have hside' := hedgeSide_int ⟨y, hy2⟩ x hxy.symm
          have hC_sub : mkCNbrs y x.1 ⊆ (hV.toSBD.torso tNode).edges := Finset.filter_subset _ _
          have hbd_G : hV'.toSBD.adh (inr ⟨y, hy2⟩) (inr x) = (hV.toSBD.torso tNode).bd (mkCNbrs y x.1) := by
            have hbt := hV.toSBD.bd_torso (t := tNode) ht_deg_sbd hC_sub
            unfold SuperbranchDecomp.adh
            exact (congrArg G.bd hside').trans hbt.symm
          rw [hbd_G]
          unfold SuperbranchDecomp.adh
          wr_set f := arenaEdgeNbr hV tNode ht_deg
          have hE_t : (S.torsoHGraph t).edges.image f = (hV.toSBD.torso tNode).edges :=
            arenaEdgeNbr_image_all hV ht_deg
          have hInj_t : Set.InjOn f (S.torsoHGraph t).edges := arenaEdgeNbr_injOn hV ht_deg
          have hV_t : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph t).verts :=
            hV.vGlob_injOn_torsoHGraph ht_cap ht_act ht_isLeaf0
          have hInc_t : ∀ e ∈ (S.torsoHGraph t).edges,
              ((S.torsoHGraph t).inc e).image (fun v => S.vGlob.getD v 0) =
                (hV.toSBD.torso tNode).inc (f e) := by
            intro e he; have he' : e ∈ S.torsoEdgeSet t := he
            simp only [SBDState.torsoHGraph, ite_eq_left he']
            exact arena_inc_image_eq_adh hVA ht_deg he'
          have hbd_c := connChipCopy_bd_image hE_t hInj_t hV_t hInc_t (hVt.toSBD.edgeSide_subset y x.1)
          exact hbd_c.symm.trans (congrArg (hV.toSBD.torso tNode).bd (hCnbrs_img y x.1))
        · -- Leaf neighbor `y` of `x.1` in `St`
          have hlf : St.activeTree.degree y ≤ 1 := hSt_leaf_deg y hy0
          let u : {u : S.ActiveNode // u ≠ tNode} := ⟨(φ ⟨y, hlf⟩).1, (φ ⟨y, hlf⟩).2.ne.symm⟩
          rw [hem_neg y hy0]
          have hu_t : S.activeTree.Adj tNode u.1 := (φ ⟨y, hlf⟩).2
          have hsymm : φ.symm ⟨u.1, hu_t⟩ = ⟨y, hlf⟩ := Equiv.symm_apply_apply φ ⟨y, hlf⟩
          have hside' := hedgeSide_rewire u hu_t x (by rw [hsymm]; exact hxy.symm)
          have hadh_eq_u : hV'.toSBD.adh (inl u) (inr x) = hV.toSBD.adh u.1 tNode := by
            unfold SuperbranchDecomp.adh; rw [hside']
          rw [hadh_eq_u]
          have he_sub : St.nLeafEdge.getD y.1 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem y hlf
          have hbd_y : hVt.toSBD.adh y x.1 = (S.torsoHGraph t).inc (St.nLeafEdge.getD y.1 0) := by
            have hlf' : hVt.toSBD.tree.degree y ≤ 1 := by
              convert hlf using 1
              exact congrArg (@SimpleGraph.degree St.ActiveNode St.activeTree y) (Subsingleton.elim _ _)
            unfold SuperbranchDecomp.adh
            rw [hVt.toSBD.edgeSide_leaf hlf' hxy.symm]
            have hlv_eq : hVt.toSBD.leafVal y hlf' = St.nLeafEdge.getD y.1 0 := rfl
            rw [hlv_eq]
            have hE_t : (S.torsoHGraph t).edges.image (arenaEdgeNbr hV tNode ht_deg) = (hV.toSBD.torso tNode).edges :=
              arenaEdgeNbr_image_all hV ht_deg
            have hInj_t : Set.InjOn (arenaEdgeNbr hV tNode ht_deg) (S.torsoHGraph t).edges :=
              arenaEdgeNbr_injOn hV ht_deg
            have hV_t : Set.InjOn (fun v => S.vGlob.getD v 0) (S.torsoHGraph t).verts :=
              hV.vGlob_injOn_torsoHGraph ht_cap ht_act ht_isLeaf0
            have hInc_t : ∀ e ∈ (S.torsoHGraph t).edges,
                ((S.torsoHGraph t).inc e).image (fun v => S.vGlob.getD v 0) =
                  (hV.toSBD.torso tNode).inc (arenaEdgeNbr hV tNode ht_deg e) := by
              intro e he; have he' : e ∈ S.torsoEdgeSet t := he
              simp only [SBDState.torsoHGraph, ite_eq_left he']
              exact arena_inc_image_eq_adh hVA ht_deg he'
            have hbd_img := connChipCopy_bd_image hE_t hInj_t hV_t hInc_t
              (Finset.singleton_subset_iff.mpr he_sub)
            rw [Finset.image_singleton] at hbd_img
            have htb := torso_bd_singleton_eq_inc hV.toSBD ht_deg_sbd (arenaEdgeNbr_adj hV ht_deg he_sub)
            have hbd_eq_inc : ((S.torsoHGraph t).bd {St.nLeafEdge.getD y.1 0}).image (fun lv => S.vGlob.getD lv 0) =
                ((S.torsoHGraph t).inc (St.nLeafEdge.getD y.1 0)).image (fun lv => S.vGlob.getD lv 0) :=
              hbd_img.symm.trans (htb.trans (hInc_t _ he_sub).symm)
            ext v
            constructor
            · intro hv
              have hv_im : S.vGlob.getD v 0 ∈ ((S.torsoHGraph t).inc (St.nLeafEdge.getD y.1 0)).image (fun lv => S.vGlob.getD lv 0) :=
                hbd_eq_inc ▸ Finset.mem_image_of_mem _ hv
              obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hv_im
              have := hV_t ((S.torsoHGraph t).inc_subset_verts he_sub hw)
                ((S.torsoHGraph t).bd_subset_verts _ hv) heq
              rwa [← this]
            · intro hv
              have hv_im : S.vGlob.getD v 0 ∈ ((S.torsoHGraph t).bd {St.nLeafEdge.getD y.1 0}).image (fun lv => S.vGlob.getD lv 0) :=
                hbd_eq_inc.symm ▸ Finset.mem_image_of_mem _ hv
              obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hv_im
              have := hV_t ((S.torsoHGraph t).bd_subset_verts _ hw)
                ((S.torsoHGraph t).inc_subset_verts he_sub hv) heq
              rwa [← this]
          rw [hbd_y]
          have hfe_eq : arenaEdgeNbr hV tNode ht_deg (St.nLeafEdge.getD y.1 0) = u.1 := by
            have hspec : (φ_to ⟨y, hlf⟩).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD y.1 0) 0) 0) 0 :=
              (hphi_fwd ⟨y, hlf⟩).choose_spec.2
            have hf_val : (arenaEdgeNbr hV tNode ht_deg (St.nLeafEdge.getD y.1 0)).1 =
                S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD y.1 0) 0) 0) 0 :=
              arenaEdgeNbr_val hV ht_deg he_sub
            exact Subtype.ext (hf_val.trans hspec.symm)
          have hinc_adh := arena_inc_image_eq_adh hVA ht_deg he_sub
          simp only [SBDState.torsoHGraph, ite_eq_left he_sub]
          rw [hinc_adh, hfe_eq]
      exact connChipCopy_isTangleUnbreakable hE_im hInj_em hVinj_vm hInc_em hxTU
  exact ⟨hPart1, hPart2, hPart3⟩

end MinorDecomp
