module

public import MinorDecomp.Dyn.WramRefineExpandMath
public import MinorDecomp.Dyn.WramPrefixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Combinatorial Theory for Refinement Component Extraction & Grafting (`WramRefineGraftMath`)

Develops the shared data layouts and pure mathematical theorems for the graft
(`refGraftComponents`, `[Dyn2023, §5.2, Steps 3–5]`):

* **Section 1 (Layouts):**
  - `RefGraftDynHdr`: 36-word active dynamic-TD header matching the shared `DynHdr` layout.
  - `RefGraftActiveTD`: flat-array representation predicate for an active `AnnotatedTD V` with
    free-ID stack `{live} ⊔ pFree[0..nFree) = Fin cap` and retired-slot invariant `bagLen = 0, par = cap`.
* **Section 2 (Clique-in-a-Bag via Deepest `topNode`):**
  - `refGraft_clique_subset_deepest_topNode`: any nonempty clique `K ⊆ X` of `H` lies in the bag
    of `D_s.topNode v*` for the vertex `v* ∈ K` maximizing `D_s.tree.depth (D_s.topNode v*)`.
* **Section 3 (Exploration Graph, Interface, and Bottom-Up `compBag` Characterizations):**
  - `refGraft_edges_of_prefix_iff`: edges of `G[D.bags F]` are exactly `⋃_{t ∈ F} D.edges t`.
  - `refGraft_assocBlockages_iff_mem_K`: blockages associated with an unblocked collected component
    `C = ξ⁻¹(K)` are precisely `{b ∈ B | Sum.inr b ∈ K}`.
  - `refGraft_openNeigh_eq_edges_union_blk`: exact formula for `openNeigh G VG C` from `D.edges` on
    `F` and `D.bag b ∩ X` on `assocBlockages C`.
  - `refGraft_compBag_eq_union_subtree` and `refGraft_openNeigh_mem_subtree_iff`: bottom-up
    recurrence computing `compBag G VG D Tpref X C t` on `compNodes_F(C)` without visiting appendices.
  - `refGraft_blocked_bag_inter_X_clique`, `refGraft_blocked_card_lt_parent`, and
    `refGraft_blocked_bag_inter_X_card_le`: generalize `collInterface_clique_in_torso` to every
    blockage `b ∈ B` (including empty blockages).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Shared Header & Active-TD Layouts -/

section RefGraftLayouts

/-- 36-word active dynamic-TD header matching the shared `DynHdr` layout. -/
structure RefGraftDynHdr where
  n : ℕ
  k : ℕ
  numColors : ℕ
  ellAut : ℕ
  B : ℕ
  cCl : ℕ
  cap : ℕ
  mLive : ℕ
  root : ℕ
  shrinkT : ℕ
  heightL : ℕ
  heightC : ℕ
  Scl : ℕ
  Swit : ℕ
  Q : ℕ
  pPar : ℕ
  pLeft : ℕ
  pRight : ℕ
  pBagLen : ℕ
  pBag : ℕ
  pEdges : ℕ
  pDep : ℕ
  pHeight : ℕ
  pSize : ℕ
  pCmp : ℕ
  pTop : ℕ
  pClState : ℕ
  pWitState : ℕ
  pClCtx : ℕ
  pWitCtx : ℕ
  pWitAcc : ℕ
  pFree : ℕ
  nFree : ℕ
  pScr : ℕ
  scrSize : ℕ
  M : ℕ

/-- Header after updating `mLive`, `root`, and `nFree`. -/
def RefGraftDynHdr.withLive (h : RefGraftDynHdr) (mLive' root' nFree' : ℕ) : RefGraftDynHdr :=
  { h with mLive := mLive', root := root', nFree := nFree' }

/-- Active flat-array encoding of an annotated binary tree decomposition `AT : AnnotatedTD V`
inside capacity `cap` with free-ID stack `free[0..nFree)` (`{live} ⊔ free[0..nFree) = Fin cap`,
retired slots having `bagLen = 0` and `par = cap`). -/
def RefGraftActiveTD {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph ℕ) (VG : Finset ℕ) (n B cap mLive rootSlot nFree : ℕ)
    (g : TdGeomArrays) (depList heightList topList freeList : List ℕ)
    (AT : AnnotatedTD V) (nid : V → ℕ) : Prop :=
  AT.IsAnnotatedTD G VG ∧
  AT.tree.IsBinary ∧
  1 ≤ B ∧
  mLive = Fintype.card V ∧
  mLive + nFree = cap ∧
  rootSlot = nid AT.tree.root ∧
  g.parList.length = cap ∧ g.leftList.length = cap ∧ g.rightList.length = cap ∧
  g.blList.length = cap ∧ g.bagFlat.length = cap * B ∧ g.edgesFlat.length = cap * (B * B) ∧
  depList.length = cap ∧ heightList.length = cap ∧ topList.length = n ∧ freeList.length = cap ∧
  Function.Injective nid ∧
  (∀ x : V, nid x < cap) ∧
  (∀ v ∈ VG, v < n) ∧
  (∀ x : V,
    (AT.bag x).card ≤ B ∧
    g.blList.getD (nid x) 0 = (AT.bag x).card ∧
    flatRow g.bagFlat B (nid x) = encodeBagRow B (AT.bag x) ∧
    flatRow g.edgesFlat (B * B) (nid x) = encodeClAdj B (bagFinGraph (AT.bag x) (AT.edges x)) ∧
    (match AT.tree.parent x with
      | none => g.parList.getD (nid x) cap = cap
      | some p => g.parList.getD (nid x) cap = nid p) ∧
    (g.leftList.getD (nid x) cap < cap →
      ∃ c : V, nid c = g.leftList.getD (nid x) cap ∧ AT.tree.parent c = some x) ∧
    (g.rightList.getD (nid x) cap < cap →
      ∃ c : V, nid c = g.rightList.getD (nid x) cap ∧ AT.tree.parent c = some x) ∧
    (g.leftList.getD (nid x) cap < cap → g.rightList.getD (nid x) cap < cap →
      g.leftList.getD (nid x) cap ≠ g.rightList.getD (nid x) cap) ∧
    (∀ c : V, AT.tree.parent c = some x →
      nid c = g.leftList.getD (nid x) cap ∨ nid c = g.rightList.getD (nid x) cap) ∧
    heightList.getD (nid x) 0 = AT.tree.height x) ∧
  (∀ (hD : AT.toRootedTD.IsRootedTD G VG) v (hv : v ∈ VG),
    topList.getD v 0 = nid (AT.toRootedTD.topNode hD hv)) ∧
  (freeList.take nFree).Nodup ∧
  (∀ s ∈ freeList.take nFree, s < cap ∧ ∀ x : V, nid x ≠ s) ∧
  (∀ s < cap, (∃ x : V, nid x = s) ∨ s ∈ freeList.take nFree) ∧
  (∀ s < cap, (∀ x : V, nid x ≠ s) → g.blList.getD s 0 = 0 ∧ g.parList.getD s cap = cap)

end RefGraftLayouts

/-! ## Section 2: Clique-in-a-Bag via Deepest `topNode` -/

section RefGraftCliqueBag

/-- For any nonempty clique `K ⊆ X` of `H` and any rooted TD `D_s` of `(H, X)`, if `vStar ∈ K`
maximizes `D_s.tree.depth (D_s.topNode v)` over `v ∈ K`, then `K ⊆ D_s.bag (D_s.topNode vStar)`. -/
theorem refGraft_clique_subset_deepest_topNode {Vs : Type*} [Fintype Vs] [DecidableEq Vs]
    {H : SimpleGraph ℕ} {X K : Finset ℕ} {Ds : RootedTD Vs}
    (hDs : Ds.IsRootedTD H X) (hKX : K ⊆ X)
    (hclique : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v)
    {vStar : ℕ} (hvStar : vStar ∈ K)
    (hmax : ∀ u (hu : u ∈ K), Ds.tree.depth (Ds.topNode hDs (hKX hu)) ≤
      Ds.tree.depth (Ds.topNode hDs (hKX hvStar))) :
    K ⊆ Ds.bag (Ds.topNode hDs (hKX hvStar)) := by
  intro u hu
  by_cases huv : u = vStar
  · subst huv; exact Ds.topNode_mem_bag hDs (hKX hvStar)
  · have hadj : H.Adj u vStar := hclique u hu vStar hvStar huv
    obtain ⟨t, hut, hvt⟩ := hDs.2.2.1 u (hKX hu) vStar (hKX hvStar) hadj
    have hanc_u : Ds.tree.Ancestor (Ds.topNode hDs (hKX hu)) t :=
      Ds.topNode_ancestor_of_mem_bag hDs (hKX hu) hut
    have hanc_v : Ds.tree.Ancestor (Ds.topNode hDs (hKX hvStar)) t :=
      Ds.topNode_ancestor_of_mem_bag hDs (hKX hvStar) hvt
    have hle : Ds.tree.depth (Ds.topNode hDs (hKX hu)) ≤
        Ds.tree.depth (Ds.topNode hDs (hKX hvStar)) := hmax u hu
    have hanc_uv : Ds.tree.Ancestor (Ds.topNode hDs (hKX hu)) (Ds.topNode hDs (hKX hvStar)) := by
      rcases Ds.tree.ancestor_total hanc_u hanc_v with h | h
      · exact h
      · have hge := Ds.tree.depth_le_of_ancestor h
        have heq := Ds.tree.eq_of_ancestor_of_depth_eq h (by wr_omega)
        exact heq ▸ Ds.tree.ancestor_refl _
    exact Ds.mem_bag_of_ancestor_of_mem_bag hDs (hKX hu) hanc_uv hanc_v hut

end RefGraftCliqueBag

/-! ## Section 3: Exploration Graph, Interface, and Bottom-Up `compBag` Characterizations -/

section RefGraftGraphMath

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any prefix `F` of an annotated TD `AT` of `(G, VG)` and vertices `u, v ∈ AT.bags F`,
`G.Adj u v` holds iff `s(u, v) ∈ AT.edges t` for some `t ∈ F`. -/
theorem refGraft_edges_of_prefix_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) {F : Finset V} (hF : AT.tree.IsPrefix F)
    {u v : ℕ} (hu : u ∈ AT.bags F) (hv : v ∈ AT.bags F) :
    G.Adj u v ↔ ∃ t ∈ F, s(u, v) ∈ AT.edges t := by
  constructor
  · intro huv
    obtain ⟨tu, htuF, hutu⟩ := (AT.mem_bags_iff).mp hu
    obtain ⟨tv, htvF, hvtv⟩ := (AT.mem_bags_iff).mp hv
    have huVG : u ∈ VG := hAT.1.1 tu hutu
    have hvVG : v ∈ VG := hAT.1.1 tv hvtv
    wr_set te := AT.toRootedTD.topEdgeNode hAT.1 huVG hvVG
    have hte_spec := AT.toRootedTD.topEdgeNode_spec hAT.1 huVG hvVG huv
    have htu_anc := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 huVG hutu
    have htv_anc := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hvVG hvtv
    have htopu_F : AT.toRootedTD.topNode hAT.1 huVG ∈ F :=
      AT.tree.ancestor_mem_of_isPrefix hF htuF htu_anc
    have htopv_F : AT.toRootedTD.topNode hAT.1 hvVG ∈ F :=
      AT.tree.ancestor_mem_of_isPrefix hF htvF htv_anc
    have hte_eq : te = AT.toRootedTD.topNode hAT.1 huVG ∨
        te = AT.toRootedTD.topNode hAT.1 hvVG := by
      have hau := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 huVG hte_spec.1.1
      have hav := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hvVG hte_spec.1.2
      rcases AT.tree.ancestor_total hau hav with h | h
      · right
        have h_u_tv : u ∈ AT.bag (AT.toRootedTD.topNode hAT.1 hvVG) :=
          AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 huVG h hav hte_spec.1.1
        have h_te_tv := hte_spec.2 _ h_u_tv (AT.toRootedTD.topNode_mem_bag hAT.1 hvVG)
        exact AT.tree.ancestor_antisymm h_te_tv hav
      · left
        have h_v_tu : v ∈ AT.bag (AT.toRootedTD.topNode hAT.1 huVG) :=
          AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hvVG h hau hte_spec.1.2
        have h_te_tu := hte_spec.2 _ (AT.toRootedTD.topNode_mem_bag hAT.1 huVG) h_v_tu
        exact AT.tree.ancestor_antisymm h_te_tu hau
    have hte_F : te ∈ F := by rcases hte_eq with h | h <;> rw [h] <;> assumption
    exact ⟨te, hte_F, (hAT.2 te s(u, v)).mpr ⟨u, huVG, v, hvVG, huVG, hvVG, huv, rfl, rfl⟩⟩
  · rintro ⟨t, _, he⟩
    obtain ⟨a, _, b, _, _, _, hab, hsym, _⟩ := (hAT.2 t s(u, v)).mp he
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm

/-- For an unblocked collected component `C = ξ⁻¹(K)` (`K` a connected component of `H - X`),
`b ∈ assocBlockages C` iff `Sum.inr b ∈ K`. -/
theorem refGraft_assocBlockages_iff_mem_K {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (_hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {K : Finset (ℕ ⊕ V)} (hKsub : K ⊆ explorationMinusX G VG D Tpref X)
    (hKconn : ((explorationGraph G VG D Tpref X).induce (K : Set (ℕ ⊕ V))).Connected)
    (hKmax : ∀ a ∈ K, ∀ b ∈ explorationMinusX G VG D Tpref X,
      (explorationGraph G VG D Tpref X).Adj a b → b ∈ K)
    (hKpre : ∀ v : ℕ, v ∈ C ↔ v ∈ VG ∧ compression G VG D Tpref X v ∈ K)
    (hCne : C.Nonempty) (hunb : IsUnblocked G VG D Tpref X C) (b : V) :
    b ∈ assocBlockages G VG D Tpref X C ↔ Sum.inr b ∈ K := by
  have hcol : IsCollectedComp G VG D Tpref X C :=
    ⟨hCne, K, hKsub, ⟨compression G VG D Tpref X hCne.choose, ((hKpre _).mp hCne.choose_spec).2⟩,
      hKconn, hKmax, hKpre⟩
  constructor
  · intro hb
    simp only [assocBlockages, hunb, ↓reduceIte, Finset.mem_filter] at hb
    obtain ⟨hbB, u, hu⟩ := hb
    obtain ⟨huC, hub⟩ := Finset.mem_inter.mp hu
    by_cases huE : u ∈ exploredVertices G VG D Tpref X
    · have hu_adh : u ∈ D.adhesion b := by
        by_contra hnot
        have hu_cmp : u ∈ D.component b :=
          (D.mem_component_iff).mpr ⟨⟨b, D.tree.ancestor_refl b, hub⟩, hnot⟩
        exact (not_mem_exploredVertices_iff hD hpref hne X (hD.1 b hub)).mpr ⟨b, hbB, hu_cmp⟩ huE
      have huK : Sum.inl u ∈ K := by
        have := ((hKpre u).mp huC).2; rwa [compression_of_explored huE] at this
      have hbH : Sum.inr b ∈ explorationMinusX G VG D Tpref X :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbB), fun hm => by
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hm; cases hEq⟩
      exact hKmax _ huK _ hbH ⟨hbB, hu_adh⟩
    · obtain ⟨b', hb'B, hu_cmp'⟩ := (not_mem_exploredVertices_iff hD hpref hne X (hD.1 b hub)).mp huE
      have hbb' : b = b' := by
        have hanc : D.tree.Ancestor b' b := D.ancestor_of_mem_component hD hu_cmp' hub
        by_contra hne'
        have hpb : ∃ p, D.tree.parent b = some p ∧ p ∈ exploration G VG D Tpref X := by
          obtain ⟨_, p, hpF, hpb⟩ :=
            (D.tree.mem_appendices_iff).mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hbB)
          exact ⟨p, hpb, hpF⟩
        obtain ⟨p, hpb, hpF⟩ := hpb
        have hanc_p := D.tree.ancestor_parent_of_ne hanc (Ne.symm hne') hpb
        have hb'F : b' ∈ exploration G VG D Tpref X :=
          D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) hpF hanc_p
        exact (D.tree.mem_appendices_iff.mp
          (appendices_exploration_eq_blockages G VG hpref hne X ▸ hb'B)).1 hb'F
      have := ((hKpre u).mp huC).2
      rw [compression_of_mem_component hD hpref hne hb'B hu_cmp', ← hbb'] at this
      exact this
  · intro hbK
    obtain ⟨v0, hv0C, hv0E⟩ := hunb
    have hv0K : Sum.inl v0 ∈ K := by
      have := ((hKpre v0).mp hv0C).2; rwa [compression_of_explored hv0E] at this
    obtain ⟨p⟩ := hKconn.preconnected ⟨Sum.inr b, hbK⟩ ⟨Sum.inl v0, hv0K⟩
    cases p with
    | @cons _ w _ hbw _ =>
      have hbw' : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) w.1 := hbw
      cases hw : w.1 with
      | inr _ =>
        rw [hw] at hbw'
        exact False.elim hbw'
      | inl u =>
        rw [hw] at hbw'
        obtain ⟨hbB, huAdh⟩ := hbw'
        have huE : u ∈ exploredVertices G VG D Tpref X :=
          adhesion_subset_exploredVertices hpref hne X hbB huAdh
        have huVG : u ∈ VG := hD.1 b (D.adhesion_subset_bag b huAdh)
        have huC : u ∈ C := (hKpre u).mpr ⟨huVG, by rw [compression_of_explored huE]; exact hw ▸ w.2⟩
        have hunb' : IsUnblocked G VG D Tpref X C := ⟨v0, hv0C, hv0E⟩
        simp only [assocBlockages, hunb', ↓reduceIte, Finset.mem_filter]
        exact ⟨hbB, u, Finset.mem_inter.mpr ⟨huC, D.adhesion_subset_bag b huAdh⟩⟩

/-- Exact formula for `openNeigh G VG C` of an unblocked collected component `C`:
vertices `x ∈ X` adjacent to `C` via an edge stored in `AT.edges t` (`t ∈ F`), together with
`AT.bag b ∩ X` for all `b ∈ assocBlockages C`. -/
theorem refGraft_openNeigh_eq_edges_union_blk {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c ω X)
    (hcol : IsCollectedComp G VG AT.toRootedTD Tpref X C)
    (hunb : IsUnblocked G VG AT.toRootedTD Tpref X C) (x : ℕ) :
    x ∈ openNeigh G VG C ↔
      (x ∈ X ∧ ∃ t ∈ exploration G VG AT.toRootedTD Tpref X,
        ∃ u ∈ C ∩ AT.bag t, s(u, x) ∈ AT.edges t) ∨
      ∃ b ∈ assocBlockages G VG AT.toRootedTD Tpref X C, x ∈ AT.bag b ∩ X := by
  wr_set F := exploration G VG AT.toRootedTD Tpref X
  have hFpref : AT.tree.IsPrefix F := exploration_isPrefix G VG AT.toRootedTD Tpref X
  have hCX : Disjoint C X :=
    Finset.disjoint_left.mpr fun v hvC hvX =>
      (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hAT.1 hpref hne hmin hvC)).2 hvX
  constructor
  · intro hxN
    obtain ⟨hxVG, _, u, huC, hux⟩ := mem_openNeigh_iff.mp hxN
    obtain ⟨C0, hC0, _, _, hNeq⟩ := lemma_4_16_unblocked hAT.1 hpref hne hmin hcol hunb
    have hxX : x ∈ X := hC0.openNeigh_subset_X (hNeq ▸ hxN)
    have hxE : x ∈ exploredVertices G VG AT.toRootedTD Tpref X :=
      closure_subset_exploredVertices hAT.1 hpref hne hmin hxX
    have huVG : u ∈ VG := (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hAT.1 hpref hne hmin huC)).1
    by_cases huE : u ∈ exploredVertices G VG AT.toRootedTD Tpref X
    · left
      obtain ⟨t, htF, hte⟩ := (refGraft_edges_of_prefix_iff hAT hFpref huE hxE).mp hux
      obtain ⟨a, _, b, _, _, _, _, hsym, htop⟩ := (hAT.2 t s(u, x)).mp hte
      have hu_bag : u ∈ AT.bag t := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hts := AT.toRootedTD.topEdgeNode_spec hAT.1 huVG hxVG hux
          rw [← htop]; exact hts.1.1
        · have hts' := AT.toRootedTD.topEdgeNode_spec hAT.1 hxVG huVG hux.symm
          rw [← htop]; exact hts'.1.2
      exact ⟨hxX, t, htF, u, Finset.mem_inter.mpr ⟨huC, hu_bag⟩, hte⟩
    · right
      obtain ⟨b, hbB, huCmp⟩ := (not_mem_exploredVertices_iff hAT.1 hpref hne X huVG).mp huE
      have hdisj_b : Disjoint (AT.component b) X := lemma_4_13 hAT.1 hpref hmin (mem_blockages_iff.mp hbB)
      have hxNotCmp : x ∉ AT.component b := fun hc => Finset.disjoint_left.mp hdisj_b hc hxX
      have hxAdh : x ∈ AT.adhesion b := by
        by_contra hna
        exact AT.component_separation hAT.1 b u huCmp x
          (Finset.mem_sdiff.mpr ⟨hxVG, fun h => by rcases Finset.mem_union.mp h with h1 | h2; exact hxNotCmp h1; exact hna h2⟩)
          hux
      have hbAssoc : b ∈ assocBlockages G VG AT.toRootedTD Tpref X C := by
        rcases hcol with ⟨hCne, K, hKsub, _, hKconn, hKmax, hKpre⟩
        rw [refGraft_assocBlockages_iff_mem_K hAT.1 hpref hne hmin hKsub hKconn hKmax hKpre hCne hunb b]
        have := ((hKpre u).mp huC).2
        rwa [compression_of_mem_component hAT.1 hpref hne hbB huCmp] at this
      exact ⟨b, hbAssoc, Finset.mem_inter.mpr ⟨AT.adhesion_subset_bag b hxAdh, hxX⟩⟩
  · rintro (⟨hxX, t, _, u, hu, hte⟩ | ⟨b, hbAssoc, hx⟩)
    · obtain ⟨huC, _⟩ := Finset.mem_inter.mp hu
      have hux : G.Adj u x := by
        obtain ⟨a, _, b, _, _, _, hab, hsym, _⟩ := (hAT.2 t s(u, x)).mp hte
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      exact mem_openNeigh_iff.mpr ⟨hmin.1.2.1 hxX, fun hxC => Finset.disjoint_left.mp hCX hxC hxX,
        u, huC, hux⟩
    · obtain ⟨hxb, hxX⟩ := Finset.mem_inter.mp hx
      have hsub := (assocBlockages_spec hAT.1 hpref hne hmin hcol hunb hbAssoc).2.2.1 hxb
      rcases Finset.mem_union.mp hsub with hxC | hxN
      · exact absurd hxX (Finset.disjoint_left.mp hCX hxC)
      · exact hxN

/-- Algebraic simplification of `compBag` for an unblocked component `C` and explored node `t ∈ F`:
`compBag C t = (D.bag t ∩ C) ∪ (openNeigh C ∩ D.bags (D.tree.subtree t))`. -/
theorem refGraft_compBag_eq_union_subtree {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {Tpref : Finset V} {X C : Finset ℕ}
    (hunb : IsUnblocked G VG D Tpref X C)
    {t : V} (htF : t ∈ exploration G VG D Tpref X) :
    compBag G VG D Tpref X C t =
      (D.bag t ∩ C) ∪ (openNeigh G VG C ∩ D.bags (D.tree.subtree t)) := by
  simp only [compBag, hunb, htF, and_self, ↓reduceIte, closedNeigh, pullNei]
  ext v
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, RootedTD.mem_component_iff]
  constructor
  · rintro (⟨hvt, hvC | hvN⟩ | ⟨hvN, ⟨⟨s, hts, hvs⟩, _⟩, _⟩)
    · exact Or.inl ⟨hvt, hvC⟩
    · exact Or.inr ⟨hvN, (D.mem_bags_iff).mpr ⟨t, D.tree.self_mem_subtree t, hvt⟩⟩
    · exact Or.inr ⟨hvN, (D.mem_bags_iff).mpr ⟨s, (D.tree.mem_subtree_iff).mpr hts, hvs⟩⟩
  · rintro (⟨hvt, hvC⟩ | ⟨hvN, hvSub⟩)
    · exact Or.inl ⟨hvt, Or.inl hvC⟩
    · by_cases hvt : v ∈ D.bag t
      · exact Or.inl ⟨hvt, Or.inr hvN⟩
      · obtain ⟨s, hsSub, hvs⟩ := (D.mem_bags_iff).mp hvSub
        exact Or.inr ⟨hvN, ⟨⟨s, (D.tree.mem_subtree_iff).mp hsSub, hvs⟩,
          fun hvAdh => hvt (D.adhesion_subset_bag t hvAdh)⟩, hvt⟩

/-- Bottom-up recurrence for `openNeigh G VG C ∩ D.bags (D.tree.subtree t)` on `compNodes_F(C)`:
for `t ∈ F` with `(C ∩ D.bag t).Nonempty` and `x ∈ openNeigh G VG C`,
`x ∈ D.bags (D.tree.subtree t)` iff `x ∈ D.bag t` or `x ∈ D.bags (D.tree.subtree c)` for some child
`c` of `t` with `c ∈ F` and `(C ∩ D.bag c).Nonempty`. -/
theorem refGraft_openNeigh_mem_subtree_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) (hunb : IsUnblocked G VG D Tpref X C)
    {t : V} (htF : t ∈ exploration G VG D Tpref X) (htC : (C ∩ D.bag t).Nonempty)
    {x : ℕ} (hxN : x ∈ openNeigh G VG C) :
    x ∈ D.bags (D.tree.subtree t) ↔
      x ∈ D.bag t ∨ ∃ ch ∈ D.tree.children t,
        ch ∈ exploration G VG D Tpref X ∧ (C ∩ D.bag ch).Nonempty ∧
        x ∈ D.bags (D.tree.subtree ch) := by
  wr_set F := exploration G VG D Tpref X
  constructor
  · intro hxSub
    by_cases hxt : x ∈ D.bag t
    · exact Or.inl hxt
    · right
      obtain ⟨hxVG, _, u, huC, hux⟩ := mem_openNeigh_iff.mp hxN
      have hxX : x ∈ X :=
        collInterface_subset_X hD hpref hne hmin hcol (by simpa [collInterface, hunb] using hxN)
      have hxE : x ∈ exploredVertices G VG D Tpref X :=
        closure_subset_exploredVertices hD hpref hne hmin hxX
      wr_set tx := D.topNode hD hxVG
      have htxF : tx ∈ F := by
        obtain ⟨s, hsF, hxs⟩ := (D.mem_bags_iff).mp hxE
        exact D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) hsF
          (D.topNode_ancestor_of_mem_bag hD hxVG hxs)
      obtain ⟨s1, hs1Sub, hxs1⟩ := (D.mem_bags_iff).mp hxSub
      have ht_s1 : D.tree.Ancestor t s1 := (D.tree.mem_subtree_iff).mp hs1Sub
      have htx_s1 : D.tree.Ancestor tx s1 := D.topNode_ancestor_of_mem_bag hD hxVG hxs1
      have ht_tx : D.tree.Ancestor t tx := by
        rcases D.tree.ancestor_total ht_s1 htx_s1 with h | h
        · exact h
        · exact absurd (D.mem_bag_of_ancestor_of_mem_bag hD hxVG h ht_s1 hxs1) hxt
      have ht_ne_tx : t ≠ tx := fun heq => hxt (heq ▸ D.topNode_mem_bag hD hxVG)
      have huVG : u ∈ VG := (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hD hpref hne hmin huC)).1
      obtain ⟨s0, hus0, hxs0⟩ := hD.2.2.1 u huVG x hxVG hux
      have hs0_comp : s0 ∈ compNodes G VG D Tpref X C := by
        simp only [compNodes, hunb, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
        by_cases hs0F : s0 ∈ F
        · exact Or.inl ⟨hs0F, u, Finset.mem_inter.mpr ⟨huC, hus0⟩⟩
        · right
          have hex_b : ∃ b ∈ blockages G VG D Tpref X, D.tree.Ancestor b s0 := by
            suffices h : ∀ d : ℕ, ∀ z : V, D.tree.depth z = d → z ∉ F →
                ∃ b ∈ D.tree.appendices F, D.tree.Ancestor b z by
              rw [← appendices_exploration_eq_blockages G VG hpref hne X]
              exact h (D.tree.depth s0) s0 rfl hs0F
            intro d; induction d with
            | zero =>
              intro z hz hnot
              have hzr := (D.tree.depth_eq_zero_iff).mp hz
              exact absurd (hzr ▸ D.tree.root_mem_of_isPrefix_nonempty
                (exploration_isPrefix G VG D Tpref X) (hne.mono (pref_subset_exploration hpref X))) hnot
            | succ d ih =>
              intro z hz hnot
              cases hpz : D.tree.parent z with
              | none =>
                exact absurd (D.tree.parent_eq_none_iff.mp hpz ▸ D.tree.root_mem_of_isPrefix_nonempty
                  (exploration_isPrefix G VG D Tpref X) (hne.mono (pref_subset_exploration hpref X))) hnot
              | some p =>
                by_cases hpF : p ∈ F
                · exact ⟨z, (D.tree.mem_appendices_iff).mpr ⟨hnot, p, hpF, hpz⟩, D.tree.ancestor_refl z⟩
                · obtain ⟨b, hb, hbp⟩ := ih p (by have := D.tree.depth_eq_succ_of_parent hpz; wr_omega) hpF
                  exact ⟨b, hb, D.tree.ancestor_trans hbp (D.tree.ancestor_of_parent hpz)⟩
          obtain ⟨b, hbB, hbs0⟩ := hex_b
          refine ⟨b, ?_, (D.tree.mem_subtree_iff).mpr hbs0⟩
          simp only [assocBlockages, hunb, ↓reduceIte, Finset.mem_filter]
          refine ⟨hbB, ?_⟩
          by_cases hu_adh : u ∈ D.adhesion b
          · exact ⟨u, Finset.mem_inter.mpr ⟨huC, D.adhesion_subset_bag b hu_adh⟩⟩
          · have huCmp : u ∈ D.component b :=
              (D.mem_component_iff).mpr ⟨⟨s0, hbs0, hus0⟩, hu_adh⟩
            rcases hcol with ⟨hCne, K, hKsub, _, hKconn, hKmax, hKpre⟩
            have hbA : b ∈ assocBlockages G VG D Tpref X C := by
              rw [refGraft_assocBlockages_iff_mem_K hD hpref hne hmin hKsub hKconn hKmax hKpre hCne hunb b]
              have := ((hKpre u).mp huC).2
              rwa [compression_of_mem_component hD hpref hne hbB huCmp] at this
            simp only [assocBlockages, hunb, ↓reduceIte, Finset.mem_filter] at hbA
            exact hbA.2
      have hex_ch : ∃ ch ∈ D.tree.children t, D.tree.Ancestor ch tx := by
        suffices h : ∀ d : ℕ, ∀ z : V, D.tree.depth z ≤ d → D.tree.Ancestor t z → t ≠ z →
            ∃ ch ∈ D.tree.children t, D.tree.Ancestor ch z from h (D.tree.depth tx) tx le_rfl ht_tx ht_ne_tx
        intro d; induction d with
        | zero =>
          intro z hz htz hne'
          have hzr := (D.tree.depth_eq_zero_iff).mp (Nat.le_zero.mp hz)
          exact absurd (D.tree.ancestor_antisymm htz (hzr ▸ D.tree.root_ancestor t)) hne'
        | succ d ih =>
          intro z hz htz hne'
          cases hpz : D.tree.parent z with
          | none =>
            exact absurd (D.tree.ancestor_antisymm htz (D.tree.parent_eq_none_iff.mp hpz ▸ D.tree.root_ancestor t)) hne'
          | some p =>
            by_cases hpt : p = t
            · exact ⟨z, (D.tree.mem_children_iff).mpr (hpt ▸ hpz), D.tree.ancestor_refl z⟩
            · have hdp := D.tree.depth_eq_succ_of_parent hpz
              obtain ⟨ch, hch, hcp⟩ := ih p (by wr_omega) (D.tree.ancestor_parent_of_ne htz hne' hpz) (Ne.symm hpt)
              exact ⟨ch, hch, D.tree.ancestor_trans hcp (D.tree.ancestor_of_parent hpz)⟩
      obtain ⟨ch, hch_child, hch_tx⟩ := hex_ch
      have hchF : ch ∈ F := D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) htxF hch_tx
      have hch_s0 : D.tree.Ancestor ch s0 :=
        D.tree.ancestor_trans hch_tx (D.topNode_ancestor_of_mem_bag hD hxVG hxs0)
      have hp_comp := compNodes_subtree_props hD hpref hne hmin hcol
      have ht_in_comp : t ∈ compNodes G VG D Tpref X C := by
        simp only [compNodes, hunb, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨htF, htC⟩
      have hhb_t : D.tree.Ancestor (homeBag G VG D Tpref X C) t := hp_comp.2.1 t ht_in_comp
      have hch_comp : ch ∈ compNodes G VG D Tpref X C := by
        suffices h : ∀ d : ℕ, ∀ z : V, D.tree.depth z ≤ d →
            z ∈ compNodes G VG D Tpref X C → D.tree.Ancestor ch z → ch ∈ compNodes G VG D Tpref X C from
          h (D.tree.depth s0) s0 le_rfl hs0_comp hch_s0
        intro d; induction d with
        | zero =>
          intro z hz hzC hcz
          have hzr := (D.tree.depth_eq_zero_iff).mp (Nat.le_zero.mp hz)
          have hch_eq := D.tree.ancestor_antisymm hcz (hzr ▸ D.tree.root_ancestor ch)
          exact hch_eq ▸ hzC
        | succ d ih =>
          intro z hz hzC hcz
          by_cases hzeq : ch = z
          · exact hzeq ▸ hzC
          · have hzhb : z ≠ homeBag G VG D Tpref X C := fun h => by
              have hpt := (D.tree.mem_children_iff).mp hch_child
              have hd1 := D.tree.depth_le_of_ancestor hhb_t
              have hd2 := D.tree.depth_eq_succ_of_parent hpt
              have hd3 := D.tree.depth_le_of_ancestor hcz
              rw [h] at hd3; wr_omega
            cases hpz : D.tree.parent z with
            | none =>
              have hzr := D.tree.parent_eq_none_iff.mp hpz
              exact absurd (D.tree.ancestor_antisymm hcz (hzr ▸ D.tree.root_ancestor ch)) hzeq
            | some p =>
              have hdp := D.tree.depth_eq_succ_of_parent hpz
              exact ih p (by wr_omega) (hp_comp.2.2.1 z hzC hzhb p hpz) (D.tree.ancestor_parent_of_ne hcz hzeq hpz)
      have hch_C : (C ∩ D.bag ch).Nonempty := by
        simp only [compNodes, hunb, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hch_comp
        rcases hch_comp with ⟨_, hneC⟩ | ⟨b, hbA, hchSub⟩
        · exact hneC
        · exfalso
          have hbB := (assocBlockages_spec hD hpref hne hmin hcol hunb hbA).1
          have hbF := D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) hchF
            ((D.tree.mem_subtree_iff).mp hchSub)
          exact (D.tree.mem_appendices_iff.mp
            (appendices_exploration_eq_blockages G VG hpref hne X ▸ hbB)).1 hbF
      exact ⟨ch, hch_child, hchF, hch_C,
        (D.mem_bags_iff).mpr ⟨tx, (D.tree.mem_subtree_iff).mpr hch_tx, D.topNode_mem_bag hD hxVG⟩⟩
  · rintro (hxt | ⟨ch, hch_child, _, _, hxCh⟩)
    · exact (D.mem_bags_iff).mpr ⟨t, D.tree.self_mem_subtree t, hxt⟩
    · obtain ⟨s, hsSub, hxs⟩ := (D.mem_bags_iff).mp hxCh
      have hpt := (D.tree.mem_children_iff).mp hch_child
      exact (D.mem_bags_iff).mpr ⟨s, (D.tree.mem_subtree_iff).mpr
        (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpt) ((D.tree.mem_subtree_iff).mp hsSub)), hxs⟩

omit [DecidableEq V] in
/-- Generalization of `collInterface_clique_in_torso` to ANY blockage `b ∈ blockages`
(even when `D.component b = ∅`). -/
theorem refGraft_blocked_bag_inter_X_clique {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} {X : Finset ℕ}
    {b : V} (hb : b ∈ blockages G VG D Tpref X) :
    ∀ u ∈ D.bag b ∩ X, ∀ v ∈ D.bag b ∩ X, u ≠ v → (torso G VG X).Adj u v := by
  intro u hu v hv huv
  obtain ⟨hub, huX⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvb, hvX⟩ := Finset.mem_inter.mp hv
  obtain ⟨p, hp⟩ := lemma_4_12 hD (mem_blockages_iff.mp hb) hub hvb
  exact ⟨huv, huX, hvX, p, hp⟩

/-- For ANY blockage `b ∈ blockages` (even when `D.component b = ∅`), `|D.bag b ∩ X| ≤ 2 * k + 2`. -/
theorem refGraft_blocked_bag_inter_X_card_le {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {b : V} (hb : b ∈ blockages G VG D Tpref X) :
    (D.bag b ∩ X).card ≤ 2 * k + 2 := by
  obtain ⟨m, Dm, _, _, hDm, hWm⟩ := exists_compact_rootedTD_of_treewidthAtMost hmin.1.2.2
  obtain ⟨t, ht⟩ := exists_bag_superset_of_clique hDm Finset.inter_subset_right
    (refGraft_blocked_bag_inter_X_clique hD hb)
  exact le_trans (Finset.card_le_card ht) (hWm t)

/-- Generalization of Lemma 4.22 of `[Dyn2023]` to ANY blockage `b ∈ blockages` (even when
`D.component b = ∅`):
if `parent b = some p` with `p ∉ Tpref`, then `(D.bag b ∩ X).card < (D.bag p).card`. -/
theorem refGraft_blocked_card_lt_parent {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {b p : V} (hb : b ∈ blockages G VG D Tpref X)
    (hbp : D.tree.parent b = some p) (hpNotW : p ∉ Tpref) :
    (D.bag b ∩ X).card < (D.bag p).card := by
  have hblk : IsBlockage G VG D Tpref X b := mem_blockages_iff.mp hb
  have hdisj := lemma_4_13 hD hpref hmin hblk
  have hbagX_sub_adh : D.bag b ∩ X ⊆ D.adhesion b := by
    intro v hv
    obtain ⟨hvb, hvX⟩ := Finset.mem_inter.mp hv
    by_contra hvNotAdh
    have hvComp : v ∈ D.component b :=
      (D.mem_component_iff).mpr ⟨⟨b, D.tree.ancestor_refl b, hvb⟩, hvNotAdh⟩
    exact Finset.disjoint_left.mp hdisj hvComp hvX
  have hadh_sub_p : D.adhesion b ⊆ D.bag p := by
    intro v hv; unfold RootedTD.adhesion at hv; rw [hbp] at hv; exact (Finset.mem_inter.mp hv).2
  have hsub_p : D.bag b ∩ X ⊆ D.bag p := hbagX_sub_adh.trans hadh_sub_p
  have hne_eq : D.bag b ∩ X ≠ D.bag p := by
    intro heq
    have hpCand : IsBlockageCandidate G VG D Tpref X p := by
      refine ⟨hpNotW, Or.inr ⟨heq ▸ Finset.inter_subset_right, ?_⟩⟩
      intro u hu v hv huv
      rw [← heq] at hu hv
      exact refGraft_blocked_bag_inter_X_clique hD hb u hu v hv huv
    have hne_pb : p ≠ b := fun h => D.tree.parent_ne_self b (h ▸ hbp)
    exact hblk.2 p hne_pb (D.tree.ancestor_of_parent hbp) hpCand
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_p, hne_eq⟩)

end RefGraftGraphMath

end MinorDecomp.Dyn
