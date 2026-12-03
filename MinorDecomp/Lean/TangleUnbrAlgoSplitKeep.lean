module

public import MinorDecomp.Lean.TangleUnbrAlgoParentLabels
public import MinorDecomp.Lean.TangleUnbrAlgoChildLabels
import MinorDecomp.Lean.TangleUnbrAlgoSplitIncidence
import MinorDecomp.Lean.TangleUnbrAlgoLocalTorso
import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData

/-!
# Full local-to-arena label preservation across a chipping split

This file completes the three label-preservation facts needed for the chipping loop of
**Korhonen, Lemma 11.4**:

* `connChipChild_incidence_labels`: the new child local store's composed vertex map
  `j ↦ vm (vOut'[j])` is injective on `H.verts` and matches every `H.inc e` with the arena
  incidence of `forward[e]` in `S'`.
* `connChipParent_reverse_labels`: the shared reverse array `reverse'` remains a left inverse
  of the updated parent forward map `F.set eNew pArena` on all active edges of the contracted
  parent local store `T`.
* `connChipSplit_other_labels`: every untouched active internal node `u ≠ t` keeps the exact
  same `torsoEdgeSet u`, global incidence images, and `reverse'` entries after the split.
-/

@[expose] public section

namespace MinorDecomp

/-- The new child local store's composed vertex map `j ↦ vm (vOut'[j])` is injective on
`H.verts` and preserves global incidence images for both moved edges and the new boundary edge. -/
theorem connChipChild_incidence_labels {G K H : HGraph ℕ ℕ} {S S' : SBDState}
    {C_loc C_ar mapOut F D vOut' : List ℕ} {vm : ℕ → ℕ}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    (hSp : IsSplitState S S' tN.val C_ar mapOut)
    (hEdges : K.edges.image (fun e => F.getD e 0) = S.torsoEdgeSet tN.val)
    (hInj : Set.InjOn (fun e => F.getD e 0) K.edges)
    (hVM : Set.InjOn vm K.verts)
    (hInc : ∀ e ∈ K.edges, (K.inc e).image vm =
      (S.hg.toHGraph.inc (F.getD e 0)).image (fun v => S.vGlob.getD v 0))
    (hC_sub : C_loc.toFinset ⊆ K.edges)
    (hC_map : C_ar = C_loc.map fun e => F.getD e 0)
    (hLen : C_ar.length ≤ mapOut.length) (hD : C_ar.length < D.length)
    (hH_edges : H.edges = Finset.range (C_loc.length + 1))
    (hV_nd : (vOut'.take (K.edgeVerts C_loc.toFinset).card).Nodup)
    (hV_set : (vOut'.take (K.edgeVerts C_loc.toFinset).card).toFinset = K.edgeVerts C_loc.toFinset)
    (hV_len : (K.edgeVerts C_loc.toFinset).card ≤ vOut'.length)
    (hH_inc_old : ∀ i (hi : i < C_loc.length),
      (H.inc i).image (fun j => vOut'.getD j 0) = K.inc (C_loc[i]'hi))
    (hH_inc_bd : (H.inc C_loc.length).image (fun j => vOut'.getD j 0) = K.bd C_loc.toFinset)
    (hH_verts_lt : ∀ e ∈ H.edges, ∀ j ∈ H.inc e, j < (K.edgeVerts C_loc.toFinset).card) :
    let c := S'.hTorsoE.getD (2 * S.teNext + 1) 0
    let forward := (mapOut.take C_ar.length ++ D.drop C_ar.length).set C_ar.length c
    let vm' := fun j => vm (vOut'.getD j 0)
    Set.InjOn vm' H.verts ∧
      ∀ e ∈ H.edges, (H.inc e).image vm' =
        (S'.hg.toHGraph.inc (forward.getD e 0)).image (fun v => S'.vGlob.getD v 0) := by
  dsimp only
  wr_set n := (K.edgeVerts C_loc.toFinset).card
  wr_set c := S'.hTorsoE.getD (2 * S.teNext + 1) 0
  wr_set forward := (mapOut.take C_ar.length ++ D.drop C_ar.length).set C_ar.length c
  have hCar_len : C_ar.length = C_loc.length := by rw [hC_map, List.length_map]
  have hCar_finset : C_loc.toFinset.image (fun e => F.getD e 0) = C_ar.toFinset := by
    ext x; simp [hC_map]
  have htake_len : (vOut'.take n).length = n := by rw [List.length_take, Nat.min_eq_left hV_len]
  have hv_mem_K : ∀ j < n, vOut'.getD j 0 ∈ K.verts := by
    intro j hj
    have hj_take : vOut'.getD j 0 ∈ (vOut'.take n).toFinset := by
      rw [List.mem_toFinset]
      have hget : (vOut'.take n)[j]'(by rw [htake_len]; exact hj) = vOut'.getD j 0 := by
        rw [List.getElem_take, List.getD_eq_getElem vOut' 0 (lt_of_lt_of_le hj hV_len)]
      rw [← hget]; exact List.getElem_mem _
    rw [hV_set] at hj_take
    exact K.edgeVerts_subset_verts hC_sub hj_take
  have hv_inj : Set.InjOn (fun j => vOut'.getD j 0) (Finset.range n) := by
    intro a ha b hb hab
    have ha' : a < (vOut'.take n).length := by rw [htake_len]; exact Finset.mem_range.mp ha
    have hb' : b < (vOut'.take n).length := by rw [htake_len]; exact Finset.mem_range.mp hb
    have ha_eq : (vOut'.take n).getD a 0 = vOut'.getD a 0 := by
      rw [List.getD_eq_getElem _ 0 ha', List.getElem_take,
        List.getD_eq_getElem vOut' 0 (lt_of_lt_of_le (Finset.mem_range.mp ha) hV_len)]
    have hb_eq : (vOut'.take n).getD b 0 = vOut'.getD b 0 := by
      rw [List.getD_eq_getElem _ 0 hb', List.getElem_take,
        List.getD_eq_getElem vOut' 0 (lt_of_lt_of_le (Finset.mem_range.mp hb) hV_len)]
    exact connChipCopy_getD_injOn hV_nd (Finset.mem_range.mpr ha') (Finset.mem_range.mpr hb')
      (by dsimp only; rw [ha_eq, hb_eq]; exact hab)
  have hH_verts_sub : H.verts ⊆ Finset.range n := by
    intro j hj
    obtain ⟨e, he, hje⟩ := HGraph.mem_verts.mp hj
    exact Finset.mem_range.mpr (hH_verts_lt e he j hje)
  constructor
  · intro a ha b hb hab
    have ha_lt : a < n := Finset.mem_range.mp (hH_verts_sub ha)
    have hb_lt : b < n := Finset.mem_range.mp (hH_verts_sub hb)
    have hveq : vOut'.getD a 0 = vOut'.getD b 0 :=
      hVM (hv_mem_K a ha_lt) (hv_mem_K b hb_lt) hab
    exact hv_inj (Finset.mem_range.mpr ha_lt) (Finset.mem_range.mpr hb_lt) hveq
  · intro e he
    have he_lt : e < C_loc.length + 1 := by rwa [hH_edges, Finset.mem_range] at he
    change (H.inc e).image (vm ∘ fun j => vOut'.getD j 0) = _
    rw [← Finset.image_image]
    by_cases hlt : e < C_loc.length
    · have hlt_ar : e < C_ar.length := hCar_len.symm ▸ hlt
      have hf_eq : forward.getD e 0 = mapOut.getD e 0 :=
        connChipSplitLabels_child_forward hLen hlt_ar
      have hCar_get : C_ar.getD e 0 = F.getD (C_loc[e]'hlt) 0 := by
        rw [List.getD_eq_getElem C_ar 0 hlt_ar]
        simp only [hC_map, List.getElem_map]
      have heK : C_loc[e]'hlt ∈ K.edges := hC_sub (List.mem_toFinset.mpr (List.getElem_mem hlt))
      rw [hH_inc_old e hlt, hf_eq, hInc _ heK, ← hCar_get]
      exact (connChipSplit_child_incidence hVA.1 hSp hlt_ar).symm
    · have he_eq : e = C_loc.length := by wr_omega
      subst he_eq
      rw [hH_inc_bd]
      have hf_eq : forward.getD C_loc.length 0 = c := by
        rw [← hCar_len]; exact connChipSplitLabels_child_boundary hLen hD
      rw [hf_eq]
      have hbd := connChipLocal_boundary_image hVA ht hEdges hInj hVM hInc hC_sub
      rw [hCar_finset] at hbd
      exact hbd.trans (connChipSplit_boundary_incidence hSp).2.symm

/-- The shared reverse array `reverse'` remains a left inverse of the updated parent forward map
`F.set eNew pArena` on every active edge of the contracted parent local store `T`. -/
theorem connChipParent_reverse_labels {G K T : HGraph ℕ ℕ} {S S' : SBDState}
    {t eNew : ℕ} {C mapOut F R : List ℕ} {A : Finset ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length) (hR : S'.hg.capE ≤ R.length)
    (hEdges : K.edges.image (fun e => F.getD e 0) = S.torsoEdgeSet t)
    (hInj : Set.InjOn (fun e => F.getD e 0) K.edges)
    (hRev : ∀ e ∈ K.edges, R.getD (F.getD e 0) 0 = e)
    (hA : A ⊆ K.edges) (hArena : A.image (fun e => F.getD e 0) = C.toFinset)
    (hNew : eNew ∉ K.edges) (hIndex : eNew < F.length)
    (hT : T.edges = insert eNew (K.edges \ A)) :
    let p := S'.hTorsoE.getD (2 * S.teNext) 0
    let c := S'.hTorsoE.getD (2 * S.teNext + 1) 0
    let forward' := F.set eNew p
    let reverse' := ((connChipSplitInversePrefix R mapOut C.length).set p eNew).set c C.length
    ∀ e ∈ T.edges, reverse'.getD (forward'.getD e 0) 0 = e := by
  dsimp only
  wr_set p := S'.hTorsoE.getD (2 * S.teNext) 0
  wr_set c := S'.hTorsoE.getD (2 * S.teNext + 1) 0
  have hb := connChipSplit_boundary_labels hSp
  intro e he
  rw [hT] at he
  rcases Finset.mem_insert.mp he with rfl | heSdiff
  · rw [hg_getD_set_self hIndex]
    exact connChipSplitLabels_parent_reverse (hb.1.trans_le hR) hb.2.2.1.symm
  · have heK := (Finset.mem_sdiff.mp heSdiff).1
    have hne_new : eNew ≠ e := fun h => hNew (h.symm ▸ heK)
    rw [hg_getD_set_ne hne_new]
    have hSurv : (K.edges \ A).image (fun e => F.getD e 0) = S.torsoEdgeSet t \ C.toFinset := by
      rw [Finset.image_sdiff_of_injOn hInj hA, hEdges, hArena]
    have heArena := Finset.mem_sdiff.mp (hSurv ▸ Finset.mem_image_of_mem (fun e => F.getD e 0) heSdiff)
    have hnotC : F.getD e 0 ∉ C := fun hm => heArena.2 (List.mem_toFinset.mpr hm)
    have hnotMoved := connChipSplit_survivor_not_moved hV hSp hLen heArena.1 hnotC
    have hneBd := connChipSplit_boundary_ne_survivor hV hSp heArena.1 hnotC
    rw [connChipSplitLabels_old_reverse hLen hnotMoved hneBd.1 hneBd.2]
    exact hRev e heK

/-- Every untouched active internal node `u ≠ t` keeps the exact same `torsoEdgeSet u`, global
incidence images, and `reverse'` entries across a chipping split at `t`. -/
theorem connChipSplit_other_labels {G : HGraph ℕ ℕ} {S S' : SBDState}
    {t u parentLocal : ℕ} {C mapOut R : List ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length)
    (hu_lt : u < S.capN) (hu_act : S.nActive.getD u 0 = 1)
    (hu_int : S.nIsLeaf.getD u 0 = 0) (hu_ne : u ≠ t) :
    let p := S'.hTorsoE.getD (2 * S.teNext) 0
    let c := S'.hTorsoE.getD (2 * S.teNext + 1) 0
    let reverse' := ((connChipSplitInversePrefix R mapOut C.length).set p parentLocal).set c C.length
    S'.torsoEdgeSet u = S.torsoEdgeSet u ∧
      (∀ e ∈ S.torsoEdgeSet u,
        (S'.hg.toHGraph.inc e).image (fun v => S'.vGlob.getD v 0) =
          (S.hg.toHGraph.inc e).image (fun v => S.vGlob.getD v 0)) ∧
      (∀ e ∈ S.torsoEdgeSet u, reverse'.getD e 0 = R.getD e 0) := by
  dsimp only
  have hdll_u := hSp.dll_other u hu_lt hu_act hu_ne
  have harena_u := hSp.arena_other u hu_lt hu_act hu_int hu_ne
  have hEdges_eq : S'.torsoEdgeSet u = S.torsoEdgeSet u := by
    unfold SBDState.torsoEdgeSet
    rw [hdll_u.1]
    congr 1
    exact List.map_congr_left fun h hh => (harena_u h hh).1
  have hu_deg : 2 ≤ S.activeTree.degree ⟨u, hu_lt, hu_act⟩ := by
    by_contra hlt
    have hl := (hV.leaf_flag ⟨u, hu_lt, hu_act⟩).1.mpr (by wr_omega)
    change S.nIsLeaf.getD u 0 = 1 at hl; wr_omega
  have hInc_eq : ∀ e ∈ S.torsoEdgeSet u,
      (S'.hg.toHGraph.inc e).image (fun v => S'.vGlob.getD v 0) =
        (S.hg.toHGraph.inc e).image (fun v => S.vGlob.getD v 0) := by
    intro e he
    have hOld := connChipTorso_half hV hu_lt hu_act hu_int he
    wr_set h := S.eToH.getD e 0
    have ha := harena_u h hOld.1
    rw [hOld.2.2] at ha
    have hinc_e : S'.hg.toHGraph.inc e = S.hg.toHGraph.inc e := ha.1 ▸ ha.2.2.2
    rw [hinc_e]
    apply Finset.image_congr
    intro lv hlv
    have he_mem : e ∈ S.hg.toHGraph.edges := by
      have := (hV.arena_edge_of_half ⟨u, hu_lt, hu_act⟩ hu_deg h hOld.1).1
      rwa [hOld.2.2] at this
    exact hSp.vGlob_old lv (hV.arena_verts_lt e he_mem lv hlv).1
  have hRev_eq : ∀ e ∈ S.torsoEdgeSet u,
      (((connChipSplitInversePrefix R mapOut C.length).set
        (S'.hTorsoE.getD (2 * S.teNext) 0) parentLocal).set
        (S'.hTorsoE.getD (2 * S.teNext + 1) 0) C.length).getD e 0 = R.getD e 0 := by
    intro e he
    have hOld := connChipTorso_half hV hu_lt hu_act hu_int he
    wr_set h := S.eToH.getD e 0
    have ha := harena_u h hOld.1
    rw [hOld.2.2] at ha
    have he2h : S'.eToH.getD e 0 = h := by rw [← ha.1]; exact ha.2.2.1
    have hb := connChipSplit_boundary_labels hSp
    have hne_p : S'.hTorsoE.getD (2 * S.teNext) 0 ≠ e := by
      intro heq
      have hinv := congrArg (fun x => S'.eToH.getD x 0) heq
      rw [hb.2.2.2.1, he2h] at hinv
      have := hOld.2.1; wr_omega
    have hne_c : S'.hTorsoE.getD (2 * S.teNext + 1) 0 ≠ e := by
      intro heq
      have hinv := congrArg (fun x => S'.eToH.getD x 0) heq
      rw [hb.2.2.2.2, he2h] at hinv
      have := hOld.2.1; wr_omega
    have hnot_moved : e ∉ mapOut.take C.length := by
      intro hm
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
      have hiC : i < C.length := by simpa only [List.length_take, Nat.min_eq_left hLen] using hi
      have hEq' : mapOut.getD i 0 = e := by
        rw [List.getElem_take] at heq
        simpa only [List.getElem_eq_getD 0] using heq
      have hMoved := connChipSplit_moved_arena hV hSp hiC
      have hHalf : S.eToH.getD (C.getD i 0) 0 = h := by
        rw [← hMoved.2.1, hEq', he2h]
      have hmemC : C.getD i 0 ∈ C := by rw [List.getD_eq_getElem C 0 hiC]; exact List.getElem_mem hiC
      have hOldC := connChipTorso_half hV hSp.t_lt hSp.t_act hSp.t_int (hSp.C_sub _ hmemC)
      have ht_node : S.hNode.getD h 0 = t := by
        rw [← hHalf]
        exact (((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mp hOldC.1).2
      have hu_node : S.hNode.getD h 0 = u :=
        (((hV.node_dll u hu_lt hu_act).2.2.1 h).mp hOld.1).2
      exact hu_ne (hu_node.symm.trans ht_node)
    exact connChipSplitLabels_old_reverse hLen hnot_moved hne_p hne_c
  exact ⟨hEdges_eq, hInc_eq, hRev_eq⟩

end MinorDecomp
