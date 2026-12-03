module

public import MinorDecomp.Lean.SBDReplaceMath
import MinorDecomp.Lean.SBDReplaceValidFields

/-!
# Validity of the state after replacing a node (Korhonen, Lemma 8.5)

`isReplacedState_valid`: a state `S'` related to a valid store `S` by `IsReplacedState`
(`SBDReplaceMath.lean`) is a valid adhesion-accurate store of `G` whose decomposition is
`𝒯 ◁ (t, 𝒯_t)`, with adhesion size at most the larger of the two, and every torso of `S'` comes
from a torso of `S` other than `t` or from a torso of `𝒯_t`. The proof uses
`IsReplacedGraph.isTree_of_replace`, `mem_treeBranch_ext`, `mem_treeBranch_rewire`,
`mem_treeBranch_int`, and `torso_bd_singleton_eq_inc`. This is the correctness part of the program
of Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`).
-/

@[expose] public section

namespace MinorDecomp

private lemma ValidSLL.weaken {head : ℕ} {nxt : List ℕ} {c₁ c₂ : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt c₁ slots) (hle : c₁ ≤ c₂) : ValidSLL head nxt c₂ slots :=
  ⟨h.nodup, fun s hs => ⟨(h.bounds s hs).1, lt_of_lt_of_le (h.bounds s hs).2 hle⟩,
   h.head_eq, h.step, h.last_zero⟩

private lemma SBDState.Valid.mem_edgeSide_iff {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {s t : S.ActiveNode} {e : ℕ} :
    e ∈ (hV.toSBD).edgeSide s t ↔
      ∃ w : S.ActiveNode, (w ∈ treeBranch S.activeTree t s ∧ S.activeTree.degree w ≤ 1) ∧
        S.nLeafEdge.getD w.1 0 = e := by
  have hmem := SuperbranchDecomp.mem_edgeSide hV.toSBD (s := s) (t := t) (e := e)
  constructor
  · intro h
    obtain ⟨he, hm⟩ := hmem.mp h
    let w := (hV.toSBD.lmap.symm ⟨e, he⟩)
    refine ⟨w.1, ⟨hm, w.2⟩, ?_⟩
    exact congrArg Subtype.val (hV.toSBD.lmap.apply_symm_apply ⟨e, he⟩)
  · rintro ⟨w, ⟨hm, hlf⟩, rfl⟩
    refine hmem.mpr ⟨hV.leaf_mem w hlf, ?_⟩
    have hEq : hV.toSBD.lmap.symm ⟨S.nLeafEdge.getD w.1 0, hV.leaf_mem w hlf⟩ = ⟨w, hlf⟩ :=
      hV.toSBD.lmap.symm_apply_apply ⟨w, hlf⟩
    rw [hEq]; exact hm

private lemma validSLL_eq_slotWalk {hd : ℕ} {nxt : List ℕ} {cap fuel : ℕ} {slots : List ℕ}
    (hsll : ValidSLL hd nxt cap slots) (hcap : cap ≤ fuel) :
    slots = slotWalk nxt fuel hd :=
  slotWalk_eq_of_validSLL hsll hcap

set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the state after the replacement
is valid. -/
theorem replacedValid_valid {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    S'.Valid G := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hact_lt' : ∀ y < S'.capN, S'.nActive.getD y 0 = 1 → y < S'.nodeNext :=
    replacedValid_act_lt hVA ht_cap ht_act ht_deg hVAt hR
  have hte_valid' : ∀ te, S'.isActiveTE te →
      S'.hNode.getD (2 * te) 0 < S'.nodeNext ∧ S'.nActive.getD (S'.hNode.getD (2 * te) 0) 0 = 1 ∧
      S'.hNode.getD (2 * te + 1) 0 < S'.nodeNext ∧ S'.nActive.getD (S'.hNode.getD (2 * te + 1) 0) 0 = 1 ∧
      S'.hNode.getD (2 * te) 0 ≠ S'.hNode.getD (2 * te + 1) 0 ∧
      S'.hOpp.getD (2 * te) 0 = 2 * te + 1 ∧ S'.hOpp.getD (2 * te + 1) 0 = 2 * te ∧
      S'.hEdge.getD (2 * te) 0 = te ∧ S'.hEdge.getD (2 * te + 1) 0 = te :=
    replacedValid_te_valid hVA ht_cap ht_act ht_deg hVAt hR
  have hnode_dll' : ∀ y < S'.capN, S'.nActive.getD y 0 = 1 →
      ValidDLL (S'.nEdgeHead.getD y 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges y) ∧
      (S'.nodeHalfEdges y).length = S'.nDeg.getD y 0 ∧
      (∀ h, h ∈ S'.nodeHalfEdges y ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = y) ∧
      (∀ h₁ ∈ S'.nodeHalfEdges y, ∀ h₂ ∈ S'.nodeHalfEdges y,
        S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂) :=
    replacedValid_node_dll hVA ht_cap ht_act ht_deg hVAt hR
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
  have hphi_fwd : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 :=
    replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} → {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    fun ℓ => ⟨(hphi_fwd ℓ).choose, (hphi_fwd ℓ).choose_spec.1⟩
  have hphi_bij : Function.Bijective φ_to :=
    replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR
  let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃ {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    Equiv.ofBijective φ_to hphi_bij
  have hRepG : IsReplacedGraph S.activeTree St.activeTree S'.activeTree tNode inl inr φ :=
    replacedValid_isReplacedGraph hVA ht_cap ht_act ht_deg hVAt hR
  have hisTree' : S'.activeTree.IsTree := hRepG.isTree_of_replace hV.isTree hVt.isTree
  have hroot_info : S'.root < S'.nodeNext ∧ S'.nActive.getD S'.root 0 = 1 :=
    replacedValid_root hVA ht_cap ht_act ht_deg hVAt hR
  have hact_bin' : ∀ y < S'.capN, S'.nActive.getD y 0 = 0 ∨ S'.nActive.getD y 0 = 1 :=
    replacedValid_active_bin hVA ht_cap ht_act ht_deg hVAt hR
  refine ⟨hR.structV, hroot_info.1, hroot_info.2, hact_lt', hact_bin', hte_valid',
    hnode_dll', hisTree', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact replacedValid_leaf_flag hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_supercubic hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_leaf_mem hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_leaf_inj hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_leaf_surj hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_par_root hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_par_nonroot hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_adh_sll hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_arena_edge_of_half hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_arena_edges_cover hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_arena_verts_lt hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_arena_verts_disj hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_arena_vGlob_inj hVA ht_cap ht_act ht_deg hVAt hR
  · exact replacedValid_node_size_eq hVA ht_cap ht_act ht_deg hVAt hR

set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the stored
adhesions of `S'` are the adhesions of its decomposition. -/
theorem replacedValid_adh_eq {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ te (hte : S'.isActiveTE te),
      ((S'.teAdhSlots te).map (fun a => S'.aVert.getD a 0)).toFinset =
      ((replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).toSBD).adh
        ⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le ((replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).te_valid te hte).1 (replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).nodeNext_le, ((replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).te_valid te hte).2.1⟩
        ⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le ((replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).te_valid te hte).2.2.1 (replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).nodeNext_le, ((replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR).te_valid te hte).2.2.2.1⟩ := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hleaf_to_hU : ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU :=
    replacedValid_leaf_to_half hVA ht_cap ht_act ht_deg hVAt hR
  have hhU_to_leaf : ∀ hU ∈ S.nodeHalfEdges t,
      ∃ l < St.nodeNext, isLeafNode St l ∧
        St.nLeafEdge.getD l 0 = S.hTorsoE.getD hU 0 ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = hU :=
    replacedValid_half_to_leaf hVA ht_cap ht_act ht_deg hVAt hR
  have hte_class : ∀ te, S'.isActiveTE te →
      (te < S.teNext ∧ S.isActiveTE te) ∨
      (∃ te_t < St.teNext, isIntTE St te_t ∧ te = S.teNext + countIntEdges St te_t) :=
    replacedValid_te_class hVA ht_cap ht_act ht_deg hVAt hR
  have hrew_iff : ∀ h < 2 * S.teNext,
      (∃ l < St.nodeNext, isLeafNode St l ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = h) ↔
      h ∈ S.nodeHalfEdges t :=
    replacedValid_rewired_iff hVA ht_cap ht_act ht_deg hVAt hR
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
  have hphi_fwd : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 :=
    replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} → {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    fun ℓ => ⟨(hphi_fwd ℓ).choose, (hphi_fwd ℓ).choose_spec.1⟩
  have hphi_val : ∀ ℓ, (φ_to ℓ).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 :=
    fun ℓ => (hphi_fwd ℓ).choose_spec.2
  have hphi_bij : Function.Bijective φ_to :=
    replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR
  let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃ {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    Equiv.ofBijective φ_to hphi_bij
  have hRepG : IsReplacedGraph S.activeTree St.activeTree S'.activeTree tNode inl inr φ :=
    replacedValid_isReplacedGraph hVA ht_cap ht_act ht_deg hVAt hR
  have hisTree' : S'.activeTree.IsTree := hRepG.isTree_of_replace hV.isTree hVt.isTree
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 :=
    replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  have hV' : S'.Valid G :=
    replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR
  -- Helper: leaf-side bijection between `S'` and `S` for any edge
  have hleaf_inl : ∀ (u : {u : S.ActiveNode // u ≠ tNode}),
      S'.activeTree.degree (inl u) ≤ 1 ↔ S.activeTree.degree u.1 ≤ 1 := by
    intro u; rw [hdeg_inl u]
  have hleaf_edge_inl : ∀ (u : {u : S.ActiveNode // u ≠ tNode}),
      S'.nLeafEdge.getD (inl u).1 0 = S.nLeafEdge.getD u.1.1 0 := fun u =>
    (hR.node_old _ (hV.active_lt _ u.1.2.1 u.1.2.2) (fun h => u.2 (Subtype.ext h))).2.2.1
  intro te hte
  rcases hte_class te hte with ⟨hlt, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
  · -- Old edge `te < S.teNext`: either external (`a ≠ t, b ≠ t`) or rewired (one endpoint was `t`)!
    have ho := hR.te_old te hlt
    have hsll := hV.adh_sll te hactS
    have hsl_eq : S'.teAdhSlots te = S.teAdhSlots te := by
      have hvalid : ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S.teAdhSlots te) := by
        rw [ho.2.1]
        refine ⟨hsll.1.nodup, fun s hs => ⟨(hsll.1.bounds s hs).1, by rw [hR.adhNext_eq]; have := (hsll.1.bounds s hs).2; wr_omega⟩,
          hsll.1.head_eq, fun j hj => ?_, fun hne => ?_⟩
        · rw [(hR.adh_old _ (hsll.1.bounds _ (List.getElem_mem (by wr_omega))).2).2]; exact hsll.1.step j hj
        · rw [(hR.adh_old _ (hsll.1.bounds _ (List.getLast_mem hne)).2).2]; exact hsll.1.last_zero hne
      exact (validSLL_eq_slotWalk (hvalid.weaken hR.structV.adhNext_le) (le_refl _)).symm
    have hmap_eq : (S'.teAdhSlots te).map (fun a => S'.aVert.getD a 0) = (S.teAdhSlots te).map (fun a => S.aVert.getD a 0) := by
      rw [hsl_eq]; exact List.map_congr_left fun a ha => (hR.adh_old a (hsll.1.bounds a ha).2).1
    rw [hmap_eq, hVA.adh_eq te hactS]
    have hvS := hV.te_valid te hactS
    have hv' := hV'.te_valid te hte
    wr_set aS : S.ActiveNode := ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩
    wr_set bS : S.ActiveNode := ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩
    wr_set a' : S'.ActiveNode := ⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le hv'.1 hV'.nodeNext_le, hv'.2.1⟩
    wr_set b' : S'.ActiveNode := ⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv'.2.2.1 hV'.nodeNext_le, hv'.2.2.2.1⟩
    have hadjS : S.activeTree.Adj aS bS := ⟨fun h => hvS.2.2.2.2.1 (congrArg Subtype.val h), te, hactS, Or.inl ⟨rfl, rfl⟩⟩
    have hadj' : S'.activeTree.Adj a' b' := ⟨fun h => hv'.2.2.2.2.1 (congrArg Subtype.val h), te, hte, Or.inl ⟨rfl, rfl⟩⟩
    -- Show `adh` on `(a', b')` in `S'` equals `adh` on `(aS, bS)` in `S`!
    have hadh_ab_eq : (hV'.toSBD).adh a' b' = (hV.toSBD).adh aS bS := by
      by_cases hat : aS = tNode
      · have hbt : bS ≠ tNode := fun h => hadjS.ne (hat.trans h.symm)
        have hb_eq : b' = inl ⟨bS, hbt⟩ := by
          have hnt1 : 2 * te + 1 ∉ S.nodeHalfEdges t := fun hm =>
            hbt (Subtype.ext ((hdll_t.2.2.1 _).mp hm).2)
          have hp1 := (hR.old_half_pres (2 * te + 1) (by wr_omega) fun l hl hlf heq =>
            hnt1 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          exact Subtype.ext hp1
        have ⟨v, hv_eq⟩ : ∃ v, a' = inr v := by
          rcases hRepG.cover a' with ⟨u, hu⟩ | ⟨v, hv⟩
          · exfalso
            have hm0 : 2 * te ∈ S.nodeHalfEdges t := (hdll_t.2.2.1 _).mpr
              ⟨⟨hvS.2.2.2.2.2.2.2.1.symm ▸ hactS, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, congrArg Subtype.val hat⟩
            obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf (2 * te) hm0
            have hrw := hR.rewired_leaf l hl hlf
            have hlopp := leaf_opp_internal hVt hintEx hlf
            have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
            have := hV.active_lt _ u.1.2.1 u.1.2.2
            have hval : S'.hNode.getD (2 * te) 0 = u.1.1 := congrArg Subtype.val hu.symm
            rw [← heq, hrw.2.2.2.2, hnm.1] at hval; wr_omega
          · exact ⟨v, hv.symm⟩
        have hadj_cross : S'.activeTree.Adj (inl ⟨bS, hbt⟩) (inr v) := by rw [← hb_eq, ← hv_eq]; exact hadj'.symm
        obtain ⟨h_tb, h_bv⟩ := (hRepG.adj_cross ⟨bS, hbt⟩ v).mp hadj_cross
        rw [hV'.toSBD.adh_symm hadj'.symm, hV.toSBD.adh_symm hadjS.symm]
        unfold SuperbranchDecomp.adh; congr 1
        ext e; rw [hV'.mem_edgeSide_iff, hV.mem_edgeSide_iff]
        constructor
        · rintro ⟨z, ⟨hz_br, hz_lf⟩, rfl⟩
          rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
          · rw [hb_eq, hv_eq, hRepG.mem_treeBranch_rewire hV.isTree hisTree' h_tb h_bv] at hz_br
            exact ⟨w.1, ⟨hat.symm ▸ hz_br, (hleaf_inl w).mp hz_lf⟩, (hleaf_edge_inl w).symm⟩
          · rw [hdeg_inr x] at hz_lf; have := x.2; wr_omega
        · rintro ⟨w, ⟨hw_br, hw_lf⟩, rfl⟩
          have hwn : w ≠ tNode := fun h => by rw [h] at hw_lf; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
          refine ⟨inl ⟨w, hwn⟩, ⟨?_, (hleaf_inl ⟨w, hwn⟩).mpr hw_lf⟩, hleaf_edge_inl ⟨w, hwn⟩⟩
          rw [hb_eq, hv_eq, hRepG.mem_treeBranch_rewire hV.isTree hisTree' h_tb h_bv]; rw [hat] at hw_br; exact hw_br
      · by_cases hbt : bS = tNode
        · have ha_eq : a' = inl ⟨aS, hat⟩ := by
            have hnt0 : 2 * te ∉ S.nodeHalfEdges t := fun hm => hat (Subtype.ext ((hdll_t.2.2.1 _).mp hm).2)
            have hp0 := (hR.old_half_pres (2 * te) (by wr_omega) fun l hl hlf heq =>
              hnt0 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
            exact Subtype.ext hp0
          have ⟨v, hv_eq⟩ : ∃ v, b' = inr v := by
            rcases hRepG.cover b' with ⟨u, hu⟩ | ⟨v, hv⟩
            · exfalso
              have hm1 : 2 * te + 1 ∈ S.nodeHalfEdges t := (hdll_t.2.2.1 _).mpr
                ⟨⟨hvS.2.2.2.2.2.2.2.2.symm ▸ hactS, Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, congrArg Subtype.val hbt⟩
              obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf (2 * te + 1) hm1
              have hrw := hR.rewired_leaf l hl hlf
              have hlopp := leaf_opp_internal hVt hintEx hlf
              have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
              have := hV.active_lt _ u.1.2.1 u.1.2.2
              have hval : S'.hNode.getD (2 * te + 1) 0 = u.1.1 := congrArg Subtype.val hu.symm
              rw [← heq, hrw.2.2.2.2, hnm.1] at hval; wr_omega
            · exact ⟨v, hv.symm⟩
          have hadj_cross : S'.activeTree.Adj (inl ⟨aS, hat⟩) (inr v) := by rw [← ha_eq, ← hv_eq]; exact hadj'
          obtain ⟨h_ta, h_av⟩ := (hRepG.adj_cross ⟨aS, hat⟩ v).mp hadj_cross
          unfold SuperbranchDecomp.adh; congr 1
          ext e; rw [hV'.mem_edgeSide_iff, hV.mem_edgeSide_iff]
          constructor
          · rintro ⟨z, ⟨hz_br, hz_lf⟩, rfl⟩
            rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
            · rw [ha_eq, hv_eq, hRepG.mem_treeBranch_rewire hV.isTree hisTree' h_ta h_av] at hz_br
              exact ⟨w.1, ⟨hbt.symm ▸ hz_br, (hleaf_inl w).mp hz_lf⟩, (hleaf_edge_inl w).symm⟩
            · rw [hdeg_inr x] at hz_lf; have := x.2; wr_omega
          · rintro ⟨w, ⟨hw_br, hw_lf⟩, rfl⟩
            have hwn : w ≠ tNode := fun h => by rw [h] at hw_lf; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
            refine ⟨inl ⟨w, hwn⟩, ⟨?_, (hleaf_inl ⟨w, hwn⟩).mpr hw_lf⟩, hleaf_edge_inl ⟨w, hwn⟩⟩
            rw [ha_eq, hv_eq, hRepG.mem_treeBranch_rewire hV.isTree hisTree' h_ta h_av]; rw [hbt] at hw_br; exact hw_br
        · have hnt0 : 2 * te ∉ S.nodeHalfEdges t := fun hm => hat (Subtype.ext ((hdll_t.2.2.1 _).mp hm).2)
          have hnt1 : 2 * te + 1 ∉ S.nodeHalfEdges t := fun hm => hbt (Subtype.ext ((hdll_t.2.2.1 _).mp hm).2)
          have ha_eq : a' = inl ⟨aS, hat⟩ := Subtype.ext
            (hR.old_half_pres (2 * te) (by wr_omega) fun l hl hlf heq => hnt0 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          have hb_eq : b' = inl ⟨bS, hbt⟩ := Subtype.ext
            (hR.old_half_pres (2 * te + 1) (by wr_omega) fun l hl hlf heq => hnt1 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          unfold SuperbranchDecomp.adh; congr 1
          ext e; rw [hV'.mem_edgeSide_iff, hV.mem_edgeSide_iff]
          constructor
          · rintro ⟨z, ⟨hz_br, hz_lf⟩, rfl⟩
            rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
            · rw [ha_eq, hb_eq, hRepG.mem_treeBranch_ext hV.isTree hisTree' hadjS.symm] at hz_br
              exact ⟨w.1, ⟨hz_br, (hleaf_inl w).mp hz_lf⟩, (hleaf_edge_inl w).symm⟩
            · rw [hdeg_inr x] at hz_lf; have := x.2; wr_omega
          · rintro ⟨w, ⟨hw_br, hw_lf⟩, rfl⟩
            have hwn : w ≠ tNode := fun h => by rw [h] at hw_lf; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
            refine ⟨inl ⟨w, hwn⟩, ⟨?_, (hleaf_inl ⟨w, hwn⟩).mpr hw_lf⟩, hleaf_edge_inl ⟨w, hwn⟩⟩
            rw [ha_eq, hb_eq, hRepG.mem_treeBranch_ext hV.isTree hisTree' hadjS.symm]; exact hw_br
    exact hadh_ab_eq.symm
  · -- Copied internal edge `te' = S.teNext + countIntEdges St te_t`!
    have htn := hR.te_new te_t hte_t hint
    obtain ⟨dstSlots, hsllD, _, hmapD⟩ := htn.2.2.2.2.2.2.2.2.1
    have hsl_eq : S'.teAdhSlots (S.teNext + countIntEdges St te_t) = dstSlots :=
      (validSLL_eq_slotWalk (hsllD.weaken hR.structV.adhNext_le) (le_refl _)).symm
    have hvSt := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
    wr_set xSt : St.ActiveNode := ⟨St.hNode.getD (2 * te_t) 0, lt_of_lt_of_le hvSt.1 hVt.nodeNext_le, hvSt.2.1⟩
    wr_set ySt : St.ActiveNode := ⟨St.hNode.getD (2 * te_t + 1) 0, lt_of_lt_of_le hvSt.2.2.1 hVt.nodeNext_le, hvSt.2.2.2.1⟩
    have hx_deg : 2 ≤ St.activeTree.degree xSt := hVt.deg_ge2_of_isLeaf_zero xSt hint.2.2.2.1
    have hy_deg : 2 ≤ St.activeTree.degree ySt := hVt.deg_ge2_of_isLeaf_zero ySt hint.2.2.2.2
    have hxy : St.activeTree.Adj xSt ySt := ⟨fun h => hvSt.2.2.2.2.1 (congrArg Subtype.val h), te_t, ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hlhs : ((S'.teAdhSlots (S.teNext + countIntEdges St te_t)).map (fun a => S'.aVert.getD a 0)).toFinset =
        ((hVt.toSBD).adh xSt ySt).image (fun lv => S.vGlob.getD lv 0) := by
      rw [hsl_eq, hmapD, List.toFinset_reverse, ← hVAt.adh_eq te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩]
      ext g; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨St.aVert.getD s 0, ⟨s, hs, rfl⟩, rfl⟩
      · rintro ⟨lv, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    rw [hlhs]
    have hv' := hV'.te_valid (S.teNext + countIntEdges St te_t) hte
    have hx_eq : (⟨S'.hNode.getD (2 * (S.teNext + countIntEdges St te_t)) 0,
        lt_of_lt_of_le hv'.1 hV'.nodeNext_le, hv'.2.1⟩ : S'.ActiveNode) = inr ⟨xSt, hx_deg⟩ :=
      Subtype.ext htn.2.1
    have hy_eq : (⟨S'.hNode.getD (2 * (S.teNext + countIntEdges St te_t) + 1) 0,
        lt_of_lt_of_le hv'.2.2.1 hV'.nodeNext_le, hv'.2.2.2.1⟩ : S'.ActiveNode) = inr ⟨ySt, hy_deg⟩ :=
      Subtype.ext htn.2.2.1
    rw [hx_eq, hy_eq]
    -- Helper: for any neighbor `u` of `tNode` in `S`, `S.vGlob` maps `(S.torsoHGraph t).inc (St.nLeafEdge[φ⁻¹ u])`
    -- onto `hV.toSBD.adh tNode u = G.bd (hV.toSBD.edgeSide tNode u)`!
    have hinc_phi : ∀ (u : {u : S.ActiveNode // S.activeTree.Adj tNode u}),
        ((S.torsoHGraph t).inc (St.nLeafEdge.getD (φ.symm u).1.1 0)).image (fun lv => S.vGlob.getD lv 0) =
        hV.toSBD.adh tNode u.1 := by
      intro u
      wr_set ℓ := φ.symm u
      have hltL := hVt.active_lt _ ℓ.1.2.1 ℓ.1.2.2
      have hlf : isLeafNode St ℓ.1.1 := ⟨hltL, ℓ.1.2.2, (hVt.leaf_flag ℓ.1).1.mpr ℓ.2⟩
      have hu := hleaf_to_hU _ hltL hlf
      rw [SBDState.torsoHGraph_inc_of_mem hu.1, ← hu.2.2, (hV.arena_edge_of_half tNode ht_deg _ hu.2.1).2.2]
      have hactU := (hdll_t.2.2.1 _).mp hu.2.1
      rw [hVA.adh_eq _ hactU.1.1]
      have hvS := hV.te_valid _ hactU.1.1
      have hop_u : S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 = u.1.1 := by
        have h1 : (φ ℓ).1.1 = u.1.1 := by simp [ℓ]
        exact (hphi_val ℓ).symm.trans h1
      rcases hactU.1.2 with c | c
      · have h0 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0,
            lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ : S.ActiveNode) = tNode :=
          Subtype.ext ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hactU.2)
        have h1 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0 + 1) 0,
            lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ : S.ActiveNode) = u.1 :=
          Subtype.ext (by dsimp only; rw [← hvS.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hop_u])
        rw [h0, h1]
      · have h1 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0 + 1) 0,
            lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ : S.ActiveNode) = tNode :=
          Subtype.ext ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hactU.2)
        have h0 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0,
            lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ : S.ActiveNode) = u.1 :=
          Subtype.ext (by dsimp only; rw [← hvS.2.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hop_u])
        rw [h0, h1, hV.toSBD.adh_symm u.2]
    -- Helper: any `w ≠ tNode` in `S` lies in `treeBranch S tNode u` for a unique neighbor `u` of `tNode`!
    have hex_nbr : ∀ w : S.ActiveNode, w ≠ tNode →
        ∃ u : {u : S.ActiveNode // S.activeTree.Adj tNode u}, w ∈ treeBranch S.activeTree tNode u.1 := by
      intro w hw
      obtain ⟨p, hp⟩ := (hV.isTree.existsUnique_path tNode w).exists
      cases p with
      | nil => exact (hw rfl).elim
      | @cons _ u _ htu p' =>
        have hnot_t : tNode ∉ p'.support := by
          have hnd := hp.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
        refine ⟨⟨u, htu⟩, mem_treeBranch_of_walk_avoid hV.isTree htu p' (adj_mem_treeBranch hV.isTree htu) fun e he hEq => ?_⟩
        exact hnot_t (p'.fst_mem_support_of_mem_edges (hEq ▸ he))
    -- Now prove equality of `((hVt.toSBD).adh xSt ySt).image S.vGlob` and `(hV'.toSBD).adh (inr xSt) (inr ySt)`!
    ext g
    simp only [Finset.mem_image, SuperbranchDecomp.adh, HGraph.mem_bd]
    constructor
    · rintro ⟨lv, ⟨⟨e₁, he₁, _, hlv₁⟩, ⟨e₂, he₂_e, he₂_not, hlv₂⟩⟩, rfl⟩
      -- `e₁` is on the `xSt`-side of `(xSt, ySt)` in `St` (`treeBranch ySt xSt`), `e₂` is on the `ySt`-side!
      rw [hVt.mem_edgeSide_iff] at he₁
      obtain ⟨ℓ₁, ⟨hℓ₁_br, hℓ₁_lf⟩, rfl⟩ := he₁
      obtain ⟨ℓ₂, hℓ₂_lf, rfl⟩ := hVt.leaf_surj e₂ he₂_e
      have hℓ₂_not : ℓ₂ ∉ treeBranch St.activeTree ySt xSt := fun hm =>
        he₂_not (hVt.mem_edgeSide_iff.mpr ⟨ℓ₂, ⟨hm, hℓ₂_lf⟩, rfl⟩)
      wr_set u₁ := φ ⟨ℓ₁, hℓ₁_lf⟩
      wr_set u₂ := φ ⟨ℓ₂, hℓ₂_lf⟩
      have hg1 : S.vGlob.getD lv 0 ∈ hV.toSBD.adh u₁.1 tNode := by
        rw [hV.toSBD.adh_symm u₁.2, ← hinc_phi u₁]
        exact Finset.mem_image.mpr ⟨lv, by simp [u₁]; exact hlv₁, rfl⟩
      have hg2 : S.vGlob.getD lv 0 ∈ hV.toSBD.adh u₂.1 tNode := by
        rw [hV.toSBD.adh_symm u₂.2, ← hinc_phi u₂]
        exact Finset.mem_image.mpr ⟨lv, by simp [u₂]; exact hlv₂, rfl⟩
      obtain ⟨ge₁, hge₁_side, _, hg_ge₁⟩ := (HGraph.mem_bd.mp hg1).1
      rw [hV.mem_edgeSide_iff] at hge₁_side
      obtain ⟨w₁, ⟨hw₁_br, hw₁_lf⟩, rfl⟩ := hge₁_side
      have hw₁_ne : w₁ ≠ tNode := fun h => by rw [h] at hw₁_lf; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
      obtain ⟨ge₂, hge₂_side, _, hg_ge₂⟩ := (HGraph.mem_bd.mp hg2).1
      rw [hV.mem_edgeSide_iff] at hge₂_side
      obtain ⟨w₂, ⟨hw₂_br, hw₂_lf⟩, rfl⟩ := hge₂_side
      have hw₂_ne : w₂ ≠ tNode := fun h => by rw [h] at hw₂_lf; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
      have hw₁_in' : inl ⟨w₁, hw₁_ne⟩ ∈ treeBranch S'.activeTree (inr ⟨ySt, hy_deg⟩) (inr ⟨xSt, hx_deg⟩) := by
        rw [hRepG.mem_treeBranch_int hV.isTree hVt.isTree hisTree' hxy.symm (u := ⟨u₁.1, u₁.2.ne.symm⟩) u₁.2 hw₁_br]
        simpa [u₁] using hℓ₁_br
      have hw₂_not' : inl ⟨w₂, hw₂_ne⟩ ∉ treeBranch S'.activeTree (inr ⟨ySt, hy_deg⟩) (inr ⟨xSt, hx_deg⟩) := by
        rw [hRepG.mem_treeBranch_int hV.isTree hVt.isTree hisTree' hxy.symm (u := ⟨u₂.1, u₂.2.ne.symm⟩) u₂.2 hw₂_br]
        simpa [u₂] using hℓ₂_not
      refine ⟨⟨S.nLeafEdge.getD w₁.1 0, ?_, hV.leaf_mem w₁ hw₁_lf, hg_ge₁⟩, ⟨S.nLeafEdge.getD w₂.1 0, hV.leaf_mem w₂ hw₂_lf, ?_, hg_ge₂⟩⟩
      · rw [hV'.mem_edgeSide_iff]
        exact ⟨inl ⟨w₁, hw₁_ne⟩, ⟨hw₁_in', (hleaf_inl ⟨w₁, hw₁_ne⟩).mpr hw₁_lf⟩, hleaf_edge_inl ⟨w₁, hw₁_ne⟩⟩
      · rw [hV'.mem_edgeSide_iff]
        rintro ⟨z, ⟨hz_br, hz_lf⟩, hze⟩
        rcases hRepG.cover z with ⟨w', rfl⟩ | ⟨x', rfl⟩
        · have hww : w'.1 = w₂ := hV.leaf_inj w'.1 w₂ ((hleaf_inl w').mp hz_lf) hw₂_lf ((hleaf_edge_inl w').symm.trans hze)
          have : w' = ⟨w₂, hw₂_ne⟩ := Subtype.ext hww
          subst this; exact hw₂_not' hz_br
        · rw [hdeg_inr x'] at hz_lf; have := x'.2; wr_omega
    · rintro ⟨⟨ge₁, hge₁_side, _, hg_ge₁⟩, ⟨ge₂, hge₂_e, hge₂_not, hg_ge₂⟩⟩
      rw [hV'.mem_edgeSide_iff] at hge₁_side
      obtain ⟨z₁, ⟨hz₁_br, hz₁_lf⟩, rfl⟩ := hge₁_side
      rcases hRepG.cover z₁ with ⟨w₁, rfl⟩ | ⟨x', rfl⟩
      swap; · rw [hdeg_inr x'] at hz₁_lf; have := x'.2; wr_omega
      obtain ⟨w₂, hw₂_lf, rfl⟩ := hV.leaf_surj ge₂ hge₂_e
      have hw₂_ne : w₂ ≠ tNode := fun h => by rw [h] at hw₂_lf; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
      have hw₂_not' : inl ⟨w₂, hw₂_ne⟩ ∉ treeBranch S'.activeTree (inr ⟨ySt, hy_deg⟩) (inr ⟨xSt, hx_deg⟩) := fun hm =>
        hge₂_not (hV'.mem_edgeSide_iff.mpr ⟨inl ⟨w₂, hw₂_ne⟩, ⟨hm, (hleaf_inl ⟨w₂, hw₂_ne⟩).mpr hw₂_lf⟩, hleaf_edge_inl ⟨w₂, hw₂_ne⟩⟩)
      obtain ⟨u₁, hu₁_br⟩ := hex_nbr w₁.1 w₁.2
      obtain ⟨u₂, hu₂_br⟩ := hex_nbr w₂ hw₂_ne
      have hℓ₁_br : (φ.symm u₁).1 ∈ treeBranch St.activeTree ySt xSt :=
        (hRepG.mem_treeBranch_int hV.isTree hVt.isTree hisTree' hxy.symm (u := ⟨u₁.1, u₁.2.ne.symm⟩) u₁.2 hu₁_br).mp hz₁_br
      have hℓ₂_not : (φ.symm u₂).1 ∉ treeBranch St.activeTree ySt xSt := fun hm =>
        hw₂_not' ((hRepG.mem_treeBranch_int hV.isTree hVt.isTree hisTree' hxy.symm (u := ⟨u₂.1, u₂.2.ne.symm⟩) u₂.2 hu₂_br).mpr hm)
      have hu12_ne : u₁ ≠ u₂ := fun h => hℓ₂_not (h ▸ hℓ₁_br)
      -- Since `u₁ ≠ u₂` are distinct neighbors of `tNode`, `w₂ ∉ treeBranch S tNode u₁` and `w₁ ∉ treeBranch S tNode u₂`!
      have hw₂_not_u1 : w₂ ∉ treeBranch S.activeTree tNode u₁.1 := by
        intro hm
        obtain ⟨q1, hq1⟩ := exists_walk_avoid_of_mem_treeBranch hV.isTree u₁.2 hm
        obtain ⟨q2, hq2⟩ := exists_walk_avoid_of_mem_treeBranch hV.isTree u₂.2 hu₂_br
        -- Path `u₁ ↝ w₂ ↝ u₂` avoids `tNode`, contradicting tree uniqueness with `u₁ ~ tNode ~ u₂`!
        have hnot_t1 : tNode ∉ q1.support := fun h =>
          notMem_treeBranch_symm (mem_treeBranch_of_walk_avoid hV.isTree u₁.2 (q1.takeUntil tNode h)
            (adj_mem_treeBranch hV.isTree u₁.2) (fun e he => hq1 e (SimpleGraph.Walk.edges_takeUntil_subset_edges q1 h he)))
            (adj_mem_treeBranch hV.isTree u₁.2.symm)
        have hnot_t2 : tNode ∉ q2.support := fun h =>
          notMem_treeBranch_symm (mem_treeBranch_of_walk_avoid hV.isTree u₂.2 (q2.takeUntil tNode h)
            (adj_mem_treeBranch hV.isTree u₂.2) (fun e he => hq2 e (SimpleGraph.Walk.edges_takeUntil_subset_edges q2 h he)))
            (adj_mem_treeBranch hV.isTree u₂.2.symm)
        have hu2_in_u1 : u₂.1 ∈ treeBranch S.activeTree tNode u₁.1 :=
          mem_treeBranch_of_walk_avoid hV.isTree u₁.2 (q1.append q2.reverse)
            (adj_mem_treeBranch hV.isTree u₁.2) fun e he hEq => by
              have ht_in : tNode ∈ e := by rw [hEq]; exact Sym2.mem_mk_left _ _
              rw [SimpleGraph.Walk.edges_append] at he
              rcases List.mem_append.mp he with h1 | h2
              · exact hnot_t1 (q1.fst_mem_support_of_mem_edges (hEq ▸ h1))
              · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
                exact hnot_t2 (q2.fst_mem_support_of_mem_edges (hEq ▸ h2))
        have ht_in_u1 : tNode ∈ treeBranch S.activeTree tNode u₁.1 :=
          mem_treeBranch_of_walk_avoid hV.isTree u₁.2 (SimpleGraph.Walk.cons u₂.2.symm SimpleGraph.Walk.nil)
            hu2_in_u1 fun e he hEq => by
              simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
              rw [he] at hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact u₂.2.ne.symm h1
              · exact hu12_ne (Subtype.ext h1.symm)
        exact notMem_treeBranch_symm ht_in_u1 (adj_mem_treeBranch hV.isTree u₁.2.symm)
      have hw₁_not_u2 : w₁.1 ∉ treeBranch S.activeTree tNode u₂.1 := by
        intro hm
        obtain ⟨q1, hq1⟩ := exists_walk_avoid_of_mem_treeBranch hV.isTree u₁.2 hu₁_br
        obtain ⟨q2, hq2⟩ := exists_walk_avoid_of_mem_treeBranch hV.isTree u₂.2 hm
        have hnot_t1 : tNode ∉ q1.support := fun h =>
          notMem_treeBranch_symm (mem_treeBranch_of_walk_avoid hV.isTree u₁.2 (q1.takeUntil tNode h)
            (adj_mem_treeBranch hV.isTree u₁.2) (fun e he => hq1 e (SimpleGraph.Walk.edges_takeUntil_subset_edges q1 h he)))
            (adj_mem_treeBranch hV.isTree u₁.2.symm)
        have hnot_t2 : tNode ∉ q2.support := fun h =>
          notMem_treeBranch_symm (mem_treeBranch_of_walk_avoid hV.isTree u₂.2 (q2.takeUntil tNode h)
            (adj_mem_treeBranch hV.isTree u₂.2) (fun e he => hq2 e (SimpleGraph.Walk.edges_takeUntil_subset_edges q2 h he)))
            (adj_mem_treeBranch hV.isTree u₂.2.symm)
        have hu1_in_u2 : u₁.1 ∈ treeBranch S.activeTree tNode u₂.1 :=
          mem_treeBranch_of_walk_avoid hV.isTree u₂.2 (q2.append q1.reverse)
            (adj_mem_treeBranch hV.isTree u₂.2) fun e he hEq => by
              have ht_in : tNode ∈ e := by rw [hEq]; exact Sym2.mem_mk_left _ _
              rw [SimpleGraph.Walk.edges_append] at he
              rcases List.mem_append.mp he with h2 | h1
              · exact hnot_t2 (q2.fst_mem_support_of_mem_edges (hEq ▸ h2))
              · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
                exact hnot_t1 (q1.fst_mem_support_of_mem_edges (hEq ▸ h1))
        have ht_in_u2 : tNode ∈ treeBranch S.activeTree tNode u₂.1 :=
          mem_treeBranch_of_walk_avoid hV.isTree u₂.2 (SimpleGraph.Walk.cons u₁.2.symm SimpleGraph.Walk.nil)
            hu1_in_u2 fun e he hEq => by
              simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
              rw [he] at hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact u₁.2.ne.symm h1
              · exact hu12_ne (Subtype.ext h1)
        exact notMem_treeBranch_symm ht_in_u2 (adj_mem_treeBranch hV.isTree u₂.2.symm)
      -- Hence `g ∈ hV.toSBD.adh tNode u₁` and `g ∈ hV.toSBD.adh tNode u₂`!
      have hw₁_lfS : S.activeTree.degree w₁.1 ≤ 1 := (hleaf_inl w₁).mp hz₁_lf
      have hg_ge₁' : g ∈ G.inc (S.nLeafEdge.getD w₁.1.1 0) := by rwa [hleaf_edge_inl w₁] at hg_ge₁
      have hg_adh1 : g ∈ hV.toSBD.adh tNode u₁.1 := by
        rw [← hV.toSBD.adh_symm u₁.2]; unfold SuperbranchDecomp.adh; rw [HGraph.mem_bd]
        refine ⟨⟨S.nLeafEdge.getD w₁.1.1 0, ?_, hV.leaf_mem w₁.1 hw₁_lfS, hg_ge₁'⟩,
          ⟨S.nLeafEdge.getD w₂.1 0, hV.leaf_mem w₂ hw₂_lf, ?_, hg_ge₂⟩⟩
        · rw [hV.mem_edgeSide_iff]; exact ⟨w₁.1, ⟨hu₁_br, hw₁_lfS⟩, rfl⟩
        · rw [hV.mem_edgeSide_iff]
          rintro ⟨w', ⟨hw'_br, hw'_lf⟩, hw'e⟩
          exact hw₂_not_u1 ((hV.leaf_inj w' w₂ hw'_lf hw₂_lf hw'e) ▸ hw'_br)
      have hg_adh2 : g ∈ hV.toSBD.adh tNode u₂.1 := by
        rw [← hV.toSBD.adh_symm u₂.2]; unfold SuperbranchDecomp.adh; rw [HGraph.mem_bd]
        refine ⟨⟨S.nLeafEdge.getD w₂.1 0, ?_, hV.leaf_mem w₂ hw₂_lf, hg_ge₂⟩,
          ⟨S.nLeafEdge.getD w₁.1.1 0, hV.leaf_mem w₁.1 hw₁_lfS, ?_, hg_ge₁'⟩⟩
        · rw [hV.mem_edgeSide_iff]; exact ⟨w₂, ⟨hu₂_br, hw₂_lf⟩, rfl⟩
        · rw [hV.mem_edgeSide_iff]
          rintro ⟨w', ⟨hw'_br, hw'_lf⟩, hw'e⟩
          exact hw₁_not_u2 ((hV.leaf_inj w' w₁.1 hw'_lf hw₁_lfS hw'e) ▸ hw'_br)
      -- Lift `g` through `hinc_phi u₁` and `hinc_phi u₂` to `lv₁, lv₂ ∈ S.torsoVertSet t`, which must be equal by `arena_vGlob_inj`!
      rw [← hinc_phi u₁] at hg_adh1; rw [← hinc_phi u₂] at hg_adh2
      obtain ⟨lv₁, hlv₁, rfl⟩ := Finset.mem_image.mp hg_adh1
      obtain ⟨lv₂, hlv₂, hvg12⟩ := Finset.mem_image.mp hg_adh2
      have he1_in : St.nLeafEdge.getD (φ.symm u₁).1.1 0 ∈ (S.torsoHGraph t).edges :=
        hVt.leaf_mem (φ.symm u₁).1 (φ.symm u₁).2
      have he2_in : St.nLeafEdge.getD (φ.symm u₂).1.1 0 ∈ (S.torsoHGraph t).edges :=
        hVt.leaf_mem (φ.symm u₂).1 (φ.symm u₂).2
      have hlv_eq : lv₂ = lv₁ := hV.arena_vGlob_inj tNode ht_deg
        lv₂ (by rw [← SBDState.torsoHGraph_verts]; exact HGraph.mem_edgeVerts.mpr ⟨_, he2_in, hlv₂⟩)
        lv₁ (by rw [← SBDState.torsoHGraph_verts]; exact HGraph.mem_edgeVerts.mpr ⟨_, he1_in, hlv₁⟩) hvg12
      subst hlv_eq
      refine ⟨lv₂, ⟨⟨_, ?_, he1_in, hlv₁⟩, ⟨_, he2_in, ?_, hlv₂⟩⟩, rfl⟩
      · rw [hVt.mem_edgeSide_iff]; exact ⟨(φ.symm u₁).1, ⟨hℓ₁_br, (φ.symm u₁).2⟩, rfl⟩
      · rw [hVt.mem_edgeSide_iff]
        rintro ⟨ℓ', ⟨hℓ'_br, hℓ'_lf⟩, hℓ'e⟩
        have hEq : ℓ' = (φ.symm u₂).1 := hVt.leaf_inj ℓ' (φ.symm u₂).1 hℓ'_lf (φ.symm u₂).2 hℓ'e
        exact hℓ₂_not (hEq ▸ hℓ'_br)

set_option maxHeartbeats 800000 in
/-- **Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`) correctness**:
Any state `S'` satisfying `IsReplacedState S St S' t nodeMap` is a valid adhesion-accurate SBD
store of `G`. -/
theorem isReplacedState_valid {G : HGraph ℕ ℕ} {S St S' : SBDState}
    {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    S'.ValidAdh G ∧
    ∃ (hV' : S'.Valid G),
      hV'.toSBD.adhSize ≤ max hVA.valid.toSBD.adhSize hVAt.valid.toSBD.adhSize ∧
      (∀ x : S'.ActiveNode, 2 ≤ S'.activeTree.degree x →
        (∃ y : S.ActiveNode, y.1 ≠ t ∧ 2 ≤ S.activeTree.degree y ∧
          (hV'.toSBD.torso x).verts = (hVA.valid.toSBD.torso y).verts) ∨
        (∃ y : St.ActiveNode, 2 ≤ St.activeTree.degree y ∧
          (hV'.toSBD.torso x).verts = ((hVAt.valid.toSBD.torso y).verts).image (fun lv => S.vGlob.getD lv 0))) := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hte_class : ∀ te, S'.isActiveTE te →
      (te < S.teNext ∧ S.isActiveTE te) ∨
      (∃ te_t < St.teNext, isIntTE St te_t ∧ te = S.teNext + countIntEdges St te_t) :=
    replacedValid_te_class hVA ht_cap ht_act ht_deg hVAt hR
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
  have hphi_fwd : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 :=
    replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} → {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    fun ℓ => ⟨(hphi_fwd ℓ).choose, (hphi_fwd ℓ).choose_spec.1⟩
  have hphi_bij : Function.Bijective φ_to :=
    replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR
  let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃ {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    Equiv.ofBijective φ_to hphi_bij
  have hRepG : IsReplacedGraph S.activeTree St.activeTree S'.activeTree tNode inl inr φ :=
    replacedValid_isReplacedGraph hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  have hV' : S'.Valid G :=
    replacedValid_valid hVA ht_cap ht_act ht_deg hVAt hR
  have hadh_eq' : ∀ te (hte : S'.isActiveTE te),
      ((S'.teAdhSlots te).map (fun a => S'.aVert.getD a 0)).toFinset =
      (hV'.toSBD).adh
        ⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV'.te_valid te hte).1 hV'.nodeNext_le, (hV'.te_valid te hte).2.1⟩
        ⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV'.te_valid te hte).2.2.1 hV'.nodeNext_le, (hV'.te_valid te hte).2.2.2.1⟩ :=
    replacedValid_adh_eq hVA ht_cap ht_act ht_deg hVAt hR
  have hVA' : S'.ValidAdh G := ⟨hV', hadh_eq'⟩
  refine ⟨hVA', hV', ?_, ?_⟩
  · -- `adhSize_le`
    unfold SuperbranchDecomp.adhSize
    apply Finset.sup_le; rintro ⟨a, b⟩ _
    by_cases hab : hV'.toSBD.tree.Adj a b
    · dsimp only; rw [ite_eq_left hab]
      have hab' := hab
      obtain ⟨_, te, hte, hor⟩ := hab'
      have hv' := hV'.te_valid te hte
      have hadh_ab : (hV'.toSBD).adh a b = ((S'.teAdhSlots te).map (fun s => S'.aVert.getD s 0)).toFinset := by
        rw [hadh_eq' te hte]
        rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have h0' : (⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le hv'.1 hV'.nodeNext_le, hv'.2.1⟩ : S'.ActiveNode) = a := Subtype.ext h0
          have h1' : (⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv'.2.2.1 hV'.nodeNext_le, hv'.2.2.2.1⟩ : S'.ActiveNode) = b := Subtype.ext h1
          rw [h0', h1']
        · have h0' : (⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le hv'.1 hV'.nodeNext_le, hv'.2.1⟩ : S'.ActiveNode) = b := Subtype.ext h0
          have h1' : (⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv'.2.2.1 hV'.nodeNext_le, hv'.2.2.2.1⟩ : S'.ActiveNode) = a := Subtype.ext h1
          rw [h0', h1']; exact (hV'.toSBD).adh_symm hab.symm
      rw [hadh_ab]
      rcases hte_class te hte with ⟨hlt, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
      · have hsll := hV.adh_sll te hactS
        have ho := hR.te_old te hlt
        have hsl_eq : S'.teAdhSlots te = S.teAdhSlots te := by
          have hvalid : ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S.teAdhSlots te) := by
            rw [ho.2.1]
            refine ⟨hsll.1.nodup, fun s hs => ⟨(hsll.1.bounds s hs).1, by rw [hR.adhNext_eq]; have := (hsll.1.bounds s hs).2; wr_omega⟩,
              hsll.1.head_eq, fun j hj => ?_, fun hne => ?_⟩
            · rw [(hR.adh_old _ (hsll.1.bounds _ (List.getElem_mem (by wr_omega))).2).2]; exact hsll.1.step j hj
            · rw [(hR.adh_old _ (hsll.1.bounds _ (List.getLast_mem hne)).2).2]; exact hsll.1.last_zero hne
          exact (validSLL_eq_slotWalk (hvalid.weaken hR.structV.adhNext_le) (le_refl _)).symm
        have hmap : (S'.teAdhSlots te).map (fun s => S'.aVert.getD s 0) = (S.teAdhSlots te).map (fun s => S.aVert.getD s 0) := by
          rw [hsl_eq]; exact List.map_congr_left fun s hs => (hR.adh_old s (hsll.1.bounds s hs).2).1
        rw [hmap, hVA.adh_eq te hactS]
        have hvS := hV.te_valid te hactS
        wr_set uS : S.ActiveNode := ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩
        wr_set vS : S.ActiveNode := ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩
        have hadjS : S.activeTree.Adj uS vS := ⟨fun h => hvS.2.2.2.2.1 (congrArg Subtype.val h), te, hactS, Or.inl ⟨rfl, rfl⟩⟩
        exact le_trans (hV.toSBD.card_adh_le_adhSize hadjS) (le_max_left _ _)
      · have htn := hR.te_new te_t hte_t hint
        obtain ⟨dstSlots, hsllD, _, hmapD⟩ := htn.2.2.2.2.2.2.2.2.1
        have hsl_eq : S'.teAdhSlots (S.teNext + countIntEdges St te_t) = dstSlots :=
          (validSLL_eq_slotWalk (hsllD.weaken hR.structV.adhNext_le) (le_refl _)).symm
        have hcard_le : (dstSlots.map fun s => S'.aVert.getD s 0).toFinset.card ≤
            ((St.teAdhSlots te_t).map fun s => St.aVert.getD s 0).toFinset.card := by
          rw [hmapD, List.toFinset_reverse]
          have h1 : ((St.teAdhSlots te_t).map fun s => S.vGlob.getD (St.aVert.getD s 0) 0).toFinset =
              (((St.teAdhSlots te_t).map fun s => St.aVert.getD s 0).toFinset).image (fun lv => S.vGlob.getD lv 0) := by
            ext g; simp [List.mem_toFinset, Finset.mem_image]
          rw [h1]; exact Finset.card_image_le
        rw [hsl_eq]
        have hactSt : St.isActiveTE te_t := ⟨hint.1, hint.2.1, hint.2.2.1⟩
        have hvSt := hVt.te_valid te_t hactSt
        wr_set uSt : St.ActiveNode := ⟨St.hNode.getD (2 * te_t) 0, lt_of_lt_of_le hvSt.1 hVt.nodeNext_le, hvSt.2.1⟩
        wr_set vSt : St.ActiveNode := ⟨St.hNode.getD (2 * te_t + 1) 0, lt_of_lt_of_le hvSt.2.2.1 hVt.nodeNext_le, hvSt.2.2.2.1⟩
        have hadjSt : St.activeTree.Adj uSt vSt := ⟨fun h => hvSt.2.2.2.2.1 (congrArg Subtype.val h), te_t, hactSt, Or.inl ⟨rfl, rfl⟩⟩
        rw [hVAt.adh_eq te_t hactSt] at hcard_le
        exact le_trans hcard_le (le_trans (hVt.toSBD.card_adh_le_adhSize hadjSt) (le_max_right _ _))
    · dsimp only; rw [ite_eq_right hab]; exact Nat.zero_le _
  · -- `torso_verts_mem`
    intro z hz
    have hverts_img : ∀ {G0 : HGraph ℕ ℕ} {S0 : SBDState} (hVA0 : S0.ValidAdh G0) (y : S0.ActiveNode),
        2 ≤ S0.activeTree.degree y →
        (hVA0.valid.toSBD.torso y).verts = (S0.torsoVertSet y.1).image (fun lv => S0.vGlob.getD lv 0) := by
      classical
      intro G0 S0 hVA0 y hy
      have hV0 := hVA0.valid
      have hdllY := hV0.node_dll y.1 y.2.1 y.2.2
      ext g
      simp only [HGraph.mem_verts, SuperbranchDecomp.torso, Finset.mem_image,
        SBDState.torsoVertSet, HGraph.mem_edgeVerts, SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨w, hw_nbr, hg⟩
        obtain ⟨_, te, hte, hor⟩ := (SimpleGraph.mem_neighborFinset ..).mp hw_nbr
        have hv := hV0.te_valid te hte
        have ⟨h, hh, hhe_te, hg_adh⟩ : ∃ h ∈ S0.nodeHalfEdges y.1, S0.hEdge.getD h 0 = te ∧
            g ∈ ((S0.teAdhSlots te).map (fun a => S0.aVert.getD a 0)).toFinset := by
          rcases hor with ⟨a, b⟩ | ⟨a, b⟩
          · refine ⟨2 * te, (hdllY.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ hte, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, a⟩,
              hv.2.2.2.2.2.2.2.1, ?_⟩
            rw [hVA0.adh_eq te hte]
            have h0 : (⟨S0.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hV0.nodeNext_le, hv.2.1⟩ : S0.ActiveNode) = y := Subtype.ext a
            have h1 : (⟨S0.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hV0.nodeNext_le, hv.2.2.2.1⟩ : S0.ActiveNode) = w := Subtype.ext b
            rw [h0, h1]
            exact (hV0.toSBD.adh_symm (s := y) (t := w) ((SimpleGraph.mem_neighborFinset ..).mp hw_nbr)).symm ▸ hg
          · refine ⟨2 * te + 1, (hdllY.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ hte, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, b⟩,
              hv.2.2.2.2.2.2.2.2, ?_⟩
            rw [hVA0.adh_eq te hte]
            have h0 : (⟨S0.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hV0.nodeNext_le, hv.2.1⟩ : S0.ActiveNode) = w := Subtype.ext a
            have h1 : (⟨S0.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hV0.nodeNext_le, hv.2.2.2.1⟩ : S0.ActiveNode) = y := Subtype.ext b
            rw [h0, h1]; exact hg
        have ha := (hV0.arena_edge_of_half y hy h hh).2.2
        rw [hhe_te] at ha; rw [← ha] at hg_adh
        obtain ⟨lv, hlv, rfl⟩ := Finset.mem_image.mp hg_adh
        exact ⟨lv, ⟨_, ⟨h, hh, rfl⟩, hlv⟩, rfl⟩
      · rintro ⟨lv, ⟨_, ⟨h, hh, rfl⟩, hlv⟩, rfl⟩
        have ha := (hV0.arena_edge_of_half y hy h hh).2.2
        have hact := (hdllY.2.2.1 h).mp hh
        have hv := hV0.te_valid _ hact.1.1
        have hg_adh : S0.vGlob.getD lv 0 ∈ ((S0.teAdhSlots (S0.hEdge.getD h 0)).map (fun a => S0.aVert.getD a 0)).toFinset := by
          rw [← ha]; exact Finset.mem_image_of_mem _ hlv
        rw [hVA0.adh_eq _ hact.1.1] at hg_adh
        rcases hact.1.2 with c | c
        · wr_set w : S0.ActiveNode := ⟨S0.hNode.getD (2 * S0.hEdge.getD h 0 + 1) 0, lt_of_lt_of_le hv.2.2.1 hV0.nodeNext_le, hv.2.2.2.1⟩
          have h0 : (⟨S0.hNode.getD (2 * S0.hEdge.getD h 0) 0, lt_of_lt_of_le hv.1 hV0.nodeNext_le, hv.2.1⟩ : S0.ActiveNode) = y :=
            Subtype.ext ((congrArg (fun k => S0.hNode.getD k 0) c).symm.trans hact.2)
          have hadj : S0.activeTree.Adj y w := ⟨fun hEq => hv.2.2.2.2.1 ((congrArg Subtype.val h0).trans (congrArg Subtype.val hEq)),
            _, hact.1.1, Or.inl ⟨congrArg Subtype.val h0, rfl⟩⟩
          rw [h0] at hg_adh
          exact ⟨w, (SimpleGraph.mem_neighborFinset ..).mpr hadj, (hV0.toSBD.adh_symm (s := y) (t := w) hadj) ▸ hg_adh⟩
        · wr_set w : S0.ActiveNode := ⟨S0.hNode.getD (2 * S0.hEdge.getD h 0) 0, lt_of_lt_of_le hv.1 hV0.nodeNext_le, hv.2.1⟩
          have h1 : (⟨S0.hNode.getD (2 * S0.hEdge.getD h 0 + 1) 0, lt_of_lt_of_le hv.2.2.1 hV0.nodeNext_le, hv.2.2.2.1⟩ : S0.ActiveNode) = y :=
            Subtype.ext ((congrArg (fun k => S0.hNode.getD k 0) c).symm.trans hact.2)
          have hadj : S0.activeTree.Adj y w := ⟨fun hEq => hv.2.2.2.2.1 ((congrArg Subtype.val hEq).symm.trans (congrArg Subtype.val h1).symm),
            _, hact.1.1, Or.inr ⟨rfl, congrArg Subtype.val h1⟩⟩
          rw [h1] at hg_adh
          exact ⟨w, (SimpleGraph.mem_neighborFinset ..).mpr hadj, hg_adh⟩
    rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
    · left
      rw [hdeg_inl u] at hz
      refine ⟨u.1, fun h => u.2 (Subtype.ext h), hz, ?_⟩
      rw [hverts_img hVA' (inl u) (by rw [hdeg_inl u]; exact hz), hverts_img hVA u.1 hz]
      have heqG := isReplacedState_other_torsoHGraph_eq hV ht_cap ht_act ht_deg hVt hR
        u.1.2.1 u.1.2.2 (fun h => u.2 (Subtype.ext h)) hz
      have htv : S'.torsoVertSet (inl u).1 = S.torsoVertSet u.1.1 := by
        rw [← SBDState.torsoHGraph_verts, ← SBDState.torsoHGraph_verts, heqG]
      rw [htv]
      refine Finset.image_congr fun lv hlv => ?_
      obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hlv
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact hR.vGlob_old lv (hV.arena_verts_lt _ (hV.arena_edge_of_half u.1 hz h hh).1 lv hve).1
    · right
      refine ⟨x.1, x.2, ?_⟩
      rw [hverts_img hVA' (inr x) hz, hverts_img hVAt x.1 x.2, Finset.image_image]
      -- `S'.torsoVertSet (inr x) = (St.torsoVertSet x).image (· + S.vNext)` and `S'.vGlob[lv + S.vNext] = S.vGlob[St.vGlob[lv]]`!
      ext g; simp only [Finset.mem_image, Function.comp_def]
      constructor
      · rintro ⟨lv, hlv, rfl⟩
        obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hlv
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
        have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
          have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h' => by
            have := (hVt.leaf_flag x.1).1.mp h'; wr_omega
          rcases h01 with h' | h' <;> wr_omega
        obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x.1.1 hltX x.1.2.2 hlX
        have hhe_eq : S'.nodeHalfEdges (inr x).1 = slots :=
          (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
        rw [hhe_eq] at hh
        have hdllSt := hVt.node_dll x.1.1 x.1.2.1 x.1.2.2
        have finish : ∀ hSt ∈ St.nodeHalfEdges x.1.1,
            lv ∈ (St.hg.toHGraph.inc (St.hTorsoE.getD hSt 0)).image (· + S.vNext) →
            ∃ a ∈ St.torsoVertSet x.1.1, S.vGlob.getD (St.vGlob.getD a 0) 0 = S'.vGlob.getD lv 0 := by
          intro hSt hhSt hmem
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
          have haSt := hVt.arena_edge_of_half x.1 x.2 hSt hhSt
          have hlt0 := (hVt.arena_verts_lt _ haSt.1 a ha).1
          exact ⟨a, HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hSt, hhSt, rfl⟩), ha⟩,
            by rw [Nat.add_comm a S.vNext, hR.vGlob_new a hlt0]⟩
        rcases (hiffX h).mp hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩
        · have htn := hR.te_new te hte hint; have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
          rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
          · rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hve
            exact finish (2 * te) ((hdllSt.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩,
              Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩) hve
          · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hve
            exact finish (2 * te + 1) ((hdllSt.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩,
              Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩) hve
        · have hrw := hR.rewired_leaf l hl hlf; have hlopp := leaf_opp_internal hVt hintEx hlf
          rw [hrw.2.2.1, hrw.2.1] at hve
          exact finish _ (hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2) hve
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨e, he, hae⟩ := HGraph.mem_edgeVerts.mp ha
        obtain ⟨hSt, hhSt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        have haSt := hVt.arena_edge_of_half x.1 x.2 hSt hhSt
        have hlt0 := (hVt.arena_verts_lt _ haSt.1 a hae).1
        refine ⟨a + S.vNext, ?_, by rw [Nat.add_comm a S.vNext, hR.vGlob_new a hlt0]⟩
        have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
        have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
          have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h' => by
            have := (hVt.leaf_flag x.1).1.mp h'; wr_omega
          rcases h01 with h' | h' <;> wr_omega
        obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x.1.1 hltX x.1.2.2 hlX
        have hhe_eq : S'.nodeHalfEdges (inr x).1 = slots :=
          (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
        have hdllSt := hVt.node_dll x.1.1 x.1.2.1 x.1.2.2
        have hact := (hdllSt.2.2.1 hSt).mp hhSt
        have hv := hVt.te_valid _ hact.1.1
        by_cases hint : isIntTE St (St.hEdge.getD hSt 0)
        · have htn := hR.te_new _ hact.1.1.2.1 hint
          rcases hact.1.2 with c | c
          · have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
            have hm : 2 * (S.teNext + countIntEdges St (St.hEdge.getD hSt 0)) ∈ S'.nodeHalfEdges (inr x).1 := by
              rw [hhe_eq, hiffX]; left; exact ⟨_, hact.1.1.2.1, hint, Or.inl ⟨hx0, rfl⟩⟩
            exact HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩), by
              rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← c]; exact Finset.mem_image_of_mem _ hae⟩
          · have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
            have hm : 2 * (S.teNext + countIntEdges St (St.hEdge.getD hSt 0)) + 1 ∈ S'.nodeHalfEdges (inr x).1 := by
              rw [hhe_eq, hiffX]; left; exact ⟨_, hact.1.1.2.1, hint, Or.inr ⟨hx1, rfl⟩⟩
            exact HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩), by
              rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← c]; exact Finset.mem_image_of_mem _ hae⟩
        · wr_set l := St.hNode.getD (St.hOpp.getD hSt 0) 0
          have hl_info : isLeafNode St l := by
            rcases hact.1.2 with c | c
            · have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
              have hl1 : l = St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 := by
                dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]
              have h01 := (hVt.leaf_flag ⟨l, lt_of_lt_of_le (hl1 ▸ hv.2.2.1) hVt.nodeNext_le, hl1 ▸ hv.2.2.2.1⟩).2
              dsimp only at h01
              have hne0 : St.nIsLeaf.getD l 0 ≠ 0 := fun h0 =>
                hint ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hx0 ▸ hlX, hl1 ▸ h0⟩
              exact ⟨hl1 ▸ hv.2.2.1, hl1 ▸ hv.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
            · have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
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
          have hm : S.eToH.getD (St.nLeafEdge.getD l 0) 0 ∈ S'.nodeHalfEdges (inr x).1 := by
            rw [hhe_eq, hiffX]; right; exact ⟨l, hl_info.1, hl_info, by rw [hopp_eq, hopp_opp, hact.2], rfl⟩
          exact HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩), by
            rw [hrw.2.2.1, hrw.2.1, hopp_eq, hopp_opp]; exact Finset.mem_image_of_mem _ hae⟩

end MinorDecomp
