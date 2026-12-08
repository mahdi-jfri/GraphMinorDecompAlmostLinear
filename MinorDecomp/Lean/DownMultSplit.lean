module

public import MinorDecomp.Lean.DownWLChainFacts
public import MinorDecomp.Lean.DownSicArena
public import MinorDecomp.Lean.DownMultMath
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Lean.SBDSplitValid
import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# One split of Lemma 9.4, by node numbers

The fix of the multiplicity in Lemma 9.4 (`lem:algdownwlsemiconmult`) splits a node `t` again and
again by two hyperedges `a, b` of its arena below its parent with the same vertex set. This file
proves what one such split does.

* The hyperedges of the arena of `t` that stay keep their vertex sets (`IsSplitState.inc_keep`).
  The new hyperedge of the arena of `t` has as vertex set the boundary of `C` in the arena
  (`IsSplitState.inc_new`), and it lies below the parent (`IsSplitState.childArena_new`).
* For `C = {a, b}` with `V(a) = V(b)`: the side of the new node is semi-internally connected when
  the sides of the children of `t` along `a` and `b` are (`pair_side_sic`); the new node has
  degree `3`, so the multiplicity of its torso is at most `3` (`multOf_le_nDeg`); and the
  adhesion size does not grow beyond `|V(a)|` (`pair_adh_le`).

The vertex sets of arena hyperedges are compared through `vGlob`, which is injective on the
vertices of the torso of `t` (`inc_eq_of_image_eq`).
-/

@[expose] public section

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}

/-- Two subsets of `T` with the same image under a map that is injective on `T` are equal. -/
lemma inc_eq_of_image_eq {f : ℕ → ℕ} {A B T : Finset ℕ} (hA : A ⊆ T) (hB : B ⊆ T)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) (h : A.image f = B.image f) : A = B := by
  ext v
  constructor
  · intro hv
    have : f v ∈ B.image f := h ▸ Finset.mem_image_of_mem f hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp this
    rwa [← hinj u (hB hu) v (hA hv) huv]
  · intro hv
    have : f v ∈ A.image f := h.symm ▸ Finset.mem_image_of_mem f hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp this
    rwa [← hinj u (hA hu) v (hB hv) huv]

/-- The adhesion slots of an old tree edge stay across a split. -/
lemma IsSplitState.adhSlots_old (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut) {te : ℕ}
    (hte : S.isActiveTE te) : S'.teAdhSlots te = S.teAdhSlots te := by
  have ⟨hsll, _, _, _⟩ := hV.adh_sll te hte
  have hhd : S'.teAdhHead.getD te 0 = S.teAdhHead.getD te 0 := (hSp.adh_old te hte.2.1).1
  have hcongr : ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S.teAdhSlots te) := by
    rw [hhd]
    refine (validSLL_mono_cap hsll hSp.adhNext_ge).congr_nxt fun s hs => ?_
    exact (hSp.aPool_old s (hsll.bounds s hs).2).2
  exact (slotWalk_eq_of_validSLL hcongr hSp.struct'.adhNext_le).symm

/-- `vGlob` is the same on the vertices of the old torso of `t`. -/
lemma IsSplitState.vGlob_torso (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut) {lv : ℕ}
    (hlv : lv ∈ S.torsoVertSet t) : S'.vGlob.getD lv 0 = S.vGlob.getD lv 0 := by
  obtain ⟨e, he, hlve⟩ := HGraph.mem_edgeVerts.mp hlv
  have heE : e ∈ S.hg.toHGraph.edges := by
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
    obtain ⟨h, hh, rfl⟩ := he
    let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
    exact (hV.arena_edge_of_half tN (hV.two_le_degree' tN hSp.t_int) h hh).1
  exact hSp.vGlob_old lv (hV.arena_verts_lt e heE lv hlve).1

/-- **The hyperedges of `t` that stay keep their vertex sets.** -/
theorem IsSplitState.inc_keep (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut) {h : ℕ}
    (hh : h ∈ S.nodeHalfEdges t) (hhC : S.hTorsoE.getD h 0 ∉ C) :
    S'.hg.toHGraph.inc (S.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0) := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  have hh' : h ∈ S'.nodeHalfEdges t := (hSp.dll_t.2 h).mpr (Or.inr ⟨hh, hhC⟩)
  have hT : S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 := hSp.arena_t_old_preserved h hh hhC
  obtain ⟨-, -, himg', hsub'⟩ := hSp.arena_t h hh'
  rw [hT] at himg' hsub'
  obtain ⟨-, -, himg⟩ := hV.arena_edge_of_half tN ht h hh
  have hactS := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hh
  have hlt : h < 2 * S.teNext := hV.half_lt hSp.t_lt hSp.t_act hh
  rw [hSp.hEdge_old h hlt, hSp.adhSlots_old hV hactS.1.1] at himg'
  have hmap_a : (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0) =
      (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0) :=
    List.map_congr_left fun a ha => (hSp.aPool_old a ((hV.adh_sll _ hactS.1.1).1.bounds a ha).2).1
  rw [hmap_a, ← himg] at himg'
  have hsub : S.hg.toHGraph.inc (S.hTorsoE.getD h 0) ⊆ S.torsoVertSet t := by
    intro lv hlv
    refine HGraph.mem_edgeVerts.mpr ⟨_, ?_, hlv⟩
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map]
    exact ⟨h, hh, rfl⟩
  have himg'' : (S'.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S.vGlob.getD lv 0) =
      (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S.vGlob.getD lv 0) := by
    rw [← himg']
    exact Finset.image_congr fun lv hlv => (hSp.vGlob_torso hV (hsub' hlv)).symm
  exact inc_eq_of_image_eq hsub' hsub (hV.arena_vGlob_inj tN ht) himg''

/-- The new half-edge at `t`. -/
lemma IsSplitState.new_half_mem (hSp : IsSplitState S S' t C mapOut) :
    2 * S.teNext ∈ S'.nodeHalfEdges t := (hSp.dll_t.2 _).mpr (Or.inl rfl)

/-- **The new hyperedge of `t`** has as vertex set the boundary of `C` in the arena. -/
theorem IsSplitState.inc_new (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut) :
    S'.hg.toHGraph.inc (S'.hTorsoE.getD (2 * S.teNext) 0) = S.hg.toHGraph.bd C.toFinset := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  obtain ⟨-, -, himg', hsub'⟩ := hSp.arena_t _ hSp.new_half_mem
  rw [hSp.hNew.2.2.2.2.1] at himg'
  rw [hSp.adh_new.2.2.2.2.1] at himg'
  have hCsub : C.toFinset ⊆ S.torsoEdgeSet t := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
  have hbd : S.hg.toHGraph.bd C.toFinset ⊆ S.torsoVertSet t := by
    intro lv hlv
    obtain ⟨⟨e, he, -, hlve⟩, -⟩ := HGraph.mem_bd.mp hlv
    exact HGraph.mem_edgeVerts.mpr ⟨e, hCsub he, hlve⟩
  have himg'' : (S'.hg.toHGraph.inc (S'.hTorsoE.getD (2 * S.teNext) 0)).image
      (fun lv => S.vGlob.getD lv 0) = (S.hg.toHGraph.bd C.toFinset).image
      (fun lv => S.vGlob.getD lv 0) := by
    rw [← himg']
    exact Finset.image_congr fun lv hlv => (hSp.vGlob_torso hV (hsub' hlv)).symm
  exact inc_eq_of_image_eq hsub' hbd (hV.arena_vGlob_inj tN ht) himg''

/-! ## The arena of `t` below its parent after the split -/

lemma childArena_sub_torso {S : SBDState} {t e : ℕ} (he : e ∈ S.childArena t) :
    e ∈ S.torsoEdgeSet t := by
  unfold childArena dwSel at he
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp he
  simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map]
  exact ⟨h, (List.mem_filter.mp hh).1, rfl⟩

lemma SBDState.Valid.torsoEdge_mem (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    e ∈ S.hg.toHGraph.edges := by
  simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
  obtain ⟨h, hh, rfl⟩ := he
  exact (hV.arena_edge_of_half tN ht h hh).1

/-- The hyperedges of `C` lie below the parent of `t`, so their tree edges are not the parent
edge. -/
lemma IsSplitState.C_below (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hCa : ∀ e ∈ C, e ∈ S.childArena t) :
    ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0 := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  intro e he
  obtain ⟨h, -, hpe, -, he'⟩ := hV.mem_childArena tN ht (hCa e he)
  rw [he']; exact hpe

/-- **The new hyperedge of `t` lies below the parent.** -/
theorem IsSplitState.childArena_new (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hCa : ∀ e ∈ C, e ∈ S.childArena t) :
    S'.hTorsoE.getD (2 * S.teNext) 0 ∈ S'.childArena t := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have hP : S'.nParEdge.getD t 0 = S.nParEdge.getD t 0 := hSp.nParEdge_eq hV (hSp.C_below hV hCa) tN
  -- `t` has a half-edge, so `S.teNext ≥ 1`.
  have hpos : 0 < S.teNext := by
    obtain ⟨e, he⟩ : ∃ e, e ∈ C := by
      have := hSp.C_ge2
      exact ⟨C.getD 0 0, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _⟩
    have := hSp.C_sub e he
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at this
    obtain ⟨h, hh, -⟩ := this
    have := hV.half_lt hSp.t_lt hSp.t_act hh
    wr_omega
  have hlt : S.nParEdge.getD t 0 < S.teNext := by
    by_cases hr : t = S.root
    · rw [hr, hV.par_root]; exact hpos
    · exact (hV.par_nonroot tN hr).1.2.1
  unfold childArena dwSel
  refine List.mem_map.mpr ⟨2 * S.teNext, List.mem_filter.mpr ⟨hSp.new_half_mem, ?_⟩, rfl⟩
  rw [hSp.hNew.2.2.2.2.1, hP]
  simp only [bne_iff_ne, ne_eq]
  wr_omega

/-- **The arena of `t` below its parent after the split**: the new hyperedge, and the old ones
outside `C`. -/
theorem IsSplitState.mem_childArena_iff (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hCa : ∀ e ∈ C, e ∈ S.childArena t) (e : ℕ) :
    e ∈ S'.childArena t ↔
      e = S'.hTorsoE.getD (2 * S.teNext) 0 ∨ (e ∈ S.childArena t ∧ e ∉ C) := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have hP : S'.nParEdge.getD t 0 = S.nParEdge.getD t 0 := hSp.nParEdge_eq hV (hSp.C_below hV hCa) tN
  constructor
  · intro he
    unfold childArena dwSel at he
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp he
    obtain ⟨hh, hne⟩ := List.mem_filter.mp hh
    rcases (hSp.dll_t.2 h).mp hh with rfl | ⟨hhS, hhC⟩
    · exact Or.inl rfl
    · right
      have hlt := hV.half_lt hSp.t_lt hSp.t_act hhS
      rw [hSp.arena_t_old_preserved h hhS hhC]
      refine ⟨?_, hhC⟩
      unfold childArena dwSel
      refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hhS, ?_⟩, rfl⟩
      rw [hSp.hEdge_old h hlt, hP] at hne
      exact hne
  · rintro (rfl | ⟨he, heC⟩)
    · exact hSp.childArena_new hV hCa
    · exact hSp.childArena_keep hV hCa he heC

/-! ## A split by two hyperedges with one vertex set -/

/-- The multiplicity of a torso is at most the degree of the node. -/
lemma multOf_le_nDeg (hV : S.Valid G) {x : ℕ} (hx : x < S.capN) (hxa : S.nActive.getD x 0 = 1) :
    multOf G S x ≤ S.nDeg.getD x 0 := by
  let xN : S.ActiveNode := ⟨x, hx, hxa⟩
  rw [multOf_eq hV xN, sbd_node_deg_eq hV xN]
  unfold HGraph.multiplicity
  refine Finset.sup_le fun e _ => (Finset.card_filter_le _ _).trans ?_
  unfold SuperbranchDecomp.torso
  dsimp only
  exact (SimpleGraph.card_neighborFinset_eq_degree (G := S.activeTree) (v := xN)).le

/-- A hyperedge of the arena of `t` has at most `adhsize` vertices. -/
lemma inc_card_le_adhSize (hVA : S.ValidAdh G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    (S.hg.toHGraph.inc e).card ≤ hVA.1.toSBD.adhSize := by
  have h1 := arena_inc_image_eq_adh hVA ht he
  have hsub : S.hg.toHGraph.inc e ⊆ S.torsoVertSet tN.1 := fun lv hlv =>
    HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩
  rw [← Finset.card_image_of_injOn (f := fun lv => S.vGlob.getD lv 0)
    (fun x hx y hy hxy => hVA.1.arena_vGlob_inj tN ht x (hsub hx) y (hsub hy) hxy), h1]
  exact hVA.1.toSBD.card_adh_le_adhSize (arenaEdgeNbr_adj hVA.1 ht he).symm

/-- The boundary of hyperedges that all have the vertex set `X` lies in `X`. -/
lemma bd_sub_of_inc_eq {H : HGraph ℕ ℕ} {C : Finset ℕ} {X : Finset ℕ}
    (hX : ∀ e ∈ C, H.inc e = X) : H.bd C ⊆ X := by
  intro v hv
  obtain ⟨⟨e, he, -, hve⟩, -⟩ := HGraph.mem_bd.mp hv
  rwa [← hX e he]

/-- If a hyperedge `f ∉ C` of `H` also has the vertex set `X`, the boundary of `C` is `X`. -/
lemma bd_eq_of_inc_eq {H : HGraph ℕ ℕ} {C : Finset ℕ} {X : Finset ℕ} (hCH : C ⊆ H.edges)
    (hX : ∀ e ∈ C, H.inc e = X) (hne : C.Nonempty) {f : ℕ} (hf : f ∈ H.edges) (hfC : f ∉ C)
    (hfX : H.inc f = X) : H.bd C = X := by
  refine Finset.Subset.antisymm (bd_sub_of_inc_eq hX) fun v hv => ?_
  obtain ⟨e, he⟩ := hne
  refine HGraph.mem_bd.mpr ⟨⟨e, he, hCH he, by rw [hX e he]; exact hv⟩, ⟨f, hf, hfC, ?_⟩⟩
  rw [hfX]; exact hv

/-- **The adhesions stay small.** After a split of `t` by hyperedges with one vertex set `X`, the
adhesion size is at most `max(adhsize, |X|)`. -/
theorem IsSplitState.adh_le_of_inc_eq (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    {X : Finset ℕ} (hX : ∀ e ∈ C, S.hg.toHGraph.inc e = X) {B : ℕ}
    (hadh : hVA.1.toSBD.adhSize ≤ B) (hXB : X.card ≤ B) :
    ∀ hV' : S'.Valid G, hV'.toSBD.adhSize ≤ B := by
  classical
  intro hV'
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  obtain ⟨hV'', tCN', tN', π, -, -, -, -, hSO⟩ := isSplitState_valid hVA hSp
  have heq : hV'.toSBD.adhSize = hV''.toSBD.adhSize := rfl
  rw [heq, hSO.adhSize_eq]
  refine max_le hadh ?_
  have hCsub : C.toFinset ⊆ S.torsoEdgeSet t := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
  have hlamC := (arena_bd_image_eq_torso_bd hVA ht hCsub).2.2.2.1
  have h1 : (S.hg.toHGraph.bd C.toFinset).card ≤ B :=
    (Finset.card_le_card (bd_sub_of_inc_eq fun e he => hX e (List.mem_toFinset.mp he))).trans hXB
  exact (le_of_eq hlamC.symm).trans h1

/-- **The side of the new node is semi-internally connected** when `C` consists of hyperedges
below the parent of `t` with one vertex set, and the sides of the children of `t` along `C`
are semi-internally connected. -/
theorem IsSplitState.side_sic_of_inc_eq (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    (hCa : ∀ e ∈ C, e ∈ S.childArena t) {X : Finset ℕ} (hX : ∀ e ∈ C, S.hg.toHGraph.inc e = X)
    (hkids : ∀ e ∈ C, G.IsSemiInternallyConnected (downSide G S (S.nbrOf e))) :
    G.IsSemiInternallyConnected (downSide G S' S.nodeNext) := by
  rw [hSp.downSide_new hVA hCa]
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  have hCT : C.toFinset ⊆ S.torsoEdgeSet t := fun e he =>
    childArena_sub_torso (hCa e (List.mem_toFinset.mp he))
  have hsicC : S.hg.toHGraph.IsSemiInternallyConnected C.toFinset :=
    HGraph.isSemiInternallyConnected_of_inc_eq (fun e he => hV.torsoEdge_mem tN ht (hCT he))
      (fun e he => hX e (List.mem_toFinset.mp he))
  have hside : ∀ e ∈ C.toFinset, downSide G S (S.nbrOf e) = sideOf G S (S.nbrOf e) t := by
    intro e he
    rw [downSide_def, (hV.nbrOf_child tN ht (hCa e (List.mem_toFinset.mp he))).2.2.2]
  have key := sic_biUnion_sides hVA tN ht hCT hsicC (fun e he => by
    rw [← hside e he]; exact hkids e (List.mem_toFinset.mp he))
  rwa [Finset.biUnion_congr rfl hside]

/-- **The new node of a split by two hyperedges** has degree `3`, so its torso has multiplicity
at most `3`. -/
theorem IsSplitState.multOf_new_le (hVA' : S'.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    (hC : C.length = 2) : multOf G S' S.nodeNext ≤ 3 := by
  have hV' := hVA'.1
  have hlt : S.nodeNext < S'.capN := by
    have := hV'.nodeNext_le; have := hSp.nodeNext_eq; wr_omega
  have := multOf_le_nDeg hV' hlt hSp.nActive_tC
  rw [hSp.nDeg_tC, hC] at this
  exact this

/-! ## The multiplicity at `t` at the end of the fix -/

/-- At most one hyperedge of the arena of `t` is not below its parent: the one of the parent
edge, and none at the root. -/
lemma torso_sdiff_childArena_card_le (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) :
    (S.torsoEdgeSet tN.1 \ (S.childArena tN.1).toFinset).card ≤ 1 := by
  by_cases hr : tN.1 = S.root
  · -- At the root every half-edge has a tree edge `≥ 1`, and the parent field is `0`.
    have hsub : S.torsoEdgeSet tN.1 ⊆ (S.childArena tN.1).toFinset := by
      intro e he
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
      obtain ⟨h, hh, rfl⟩ := he
      have hact := ((hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.1 h).mp hh
      refine List.mem_toFinset.mpr ?_
      unfold childArena dwSel
      refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, ?_⟩, rfl⟩
      rw [hr, hV.par_root]
      have := hact.1.1.1
      simp only [bne_iff_ne, ne_eq]
      wr_omega
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    simp
  · obtain ⟨hp, -, -, -, hcA, -, -, -⟩ := hV.childArena_facts tN hr ht
    rw [hcA]
    refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_singleton (S.hTorsoE.getD hp 0)).le
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
    by_contra hne
    exact he2 (Finset.mem_sdiff.mpr ⟨he1, hne⟩)

/-- **If the hyperedges of `t` below its parent have distinct vertex sets**, the torso of `t`
has multiplicity at most `2`: a vertex set can be shared by one of them and by the hyperedge of
the parent edge only. -/
theorem multOf_le_two (hVA : S.ValidAdh G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0)
    (hinj : ∀ e₁ ∈ S.childArena t, ∀ e₂ ∈ S.childArena t,
      S.hg.toHGraph.inc e₁ = S.hg.toHGraph.inc e₂ → e₁ = e₂) :
    multOf G S t ≤ 2 := by
  classical
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN htl
  have hsubV : ∀ e ∈ S.torsoEdgeSet t, S.hg.toHGraph.inc e ⊆ S.torsoVertSet t :=
    fun e he lv hlv => HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩
  rw [multOf_eq hV tN]
  unfold HGraph.multiplicity
  refine Finset.sup_le fun s _ => ?_
  unfold HGraph.edgeMult
  wr_set T := (S.torsoEdgeSet t).filter fun e =>
    (S.hg.toHGraph.inc e).image (fun lv => S.vGlob.getD lv 0) = hV.toSBD.adh s tN with hT
  have hF : ((hV.toSBD.torso tN).edges.filter fun s' =>
      (hV.toSBD.torso tN).inc s' = (hV.toSBD.torso tN).inc s) ⊆
      T.image (arenaEdgeNbr hV tN ht) := by
    intro s' hs'
    obtain ⟨hs'1, hs'2⟩ := Finset.mem_filter.mp hs'
    have hs'n : s' ∈ S.activeTree.neighborFinset tN := hs'1
    rw [← arenaEdgeNbr_image_all hV ht] at hs'n
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs'n
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
    rw [arena_inc_image_eq_adh hVA ht he]
    exact hs'2
  refine (Finset.card_le_card hF).trans (Finset.card_image_le.trans ?_)
  -- Two hyperedges of `T` have the same vertex set.
  have hsame : ∀ e₁ ∈ T, ∀ e₂ ∈ T, S.hg.toHGraph.inc e₁ = S.hg.toHGraph.inc e₂ := by
    intro e₁ h₁ e₂ h₂
    obtain ⟨h₁T, h₁i⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂T, h₂i⟩ := Finset.mem_filter.mp h₂
    exact inc_eq_of_image_eq (hsubV e₁ h₁T) (hsubV e₂ h₂T) (hV.arena_vGlob_inj tN ht)
      (h₁i.trans h₂i.symm)
  have h1 : (T ∩ (S.childArena t).toFinset).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    obtain ⟨h₁T, h₁c⟩ := Finset.mem_inter.mp h₁
    obtain ⟨h₂T, h₂c⟩ := Finset.mem_inter.mp h₂
    exact hinj e₁ (List.mem_toFinset.mp h₁c) e₂ (List.mem_toFinset.mp h₂c) (hsame e₁ h₁T e₂ h₂T)
  have h2 : (T \ (S.childArena t).toFinset).card ≤ 1 := by
    refine (Finset.card_le_card fun e he => ?_).trans (torso_sdiff_childArena_card_le hV tN ht)
    obtain ⟨heT, hec⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp heT).1, hec⟩
  calc T.card = (T ∩ (S.childArena t).toFinset ∪ T \ (S.childArena t).toFinset).card := by
        rw [Finset.union_comm, Finset.sdiff_union_inter]
    _ ≤ (T ∩ (S.childArena t).toFinset).card + (T \ (S.childArena t).toFinset).card :=
        Finset.card_union_le _ _
    _ ≤ 2 := by wr_omega

/-- **The end of the fix at `t`**: if `t` has degree at most `3`, or its hyperedges below its
parent have distinct vertex sets, the torso of `t` has multiplicity at most `3`. -/
theorem multOf_le_three (hVA : S.ValidAdh G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0)
    (h : S.nDeg.getD t 0 ≤ 3 ∨ ∀ e₁ ∈ S.childArena t, ∀ e₂ ∈ S.childArena t,
      S.hg.toHGraph.inc e₁ = S.hg.toHGraph.inc e₂ → e₁ = e₂) :
    multOf G S t ≤ 3 := by
  rcases h with h | h
  · exact (multOf_le_nDeg hVA.1 htc hta).trans h
  · exact (multOf_le_two hVA htc hta htl h).trans (by wr_omega)

/-- **The new hyperedge is new**: it differs from every old hyperedge of `t` below its parent
that stays, since its half-edge `2 · teNext` is new. -/
theorem IsSplitState.new_ne_kept (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut) {e : ℕ}
    (he : e ∈ S.childArena t) (heC : e ∉ C) : S'.hTorsoE.getD (2 * S.teNext) 0 ≠ e := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  obtain ⟨h, hh, -, rfl, -⟩ := hV.mem_childArena tN ht he
  have hlt := hV.half_lt hSp.t_lt hSp.t_act hh
  have hh' : h ∈ S'.nodeHalfEdges t := (hSp.dll_t.2 h).mpr (Or.inr ⟨hh, heC⟩)
  have hT : S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 := hSp.arena_t_old_preserved h hh heC
  have h1 := (hSp.arena_t h hh').2.1
  have h2 := (hSp.arena_t _ hSp.new_half_mem).2.1
  intro heq
  rw [hT] at h1
  rw [heq, h1] at h2
  wr_omega

end MinorDecomp
