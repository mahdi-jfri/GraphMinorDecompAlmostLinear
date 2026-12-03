module

public import MinorDecomp.Lean.SBDReplaceMath

/-!
# Validity after replacing a node: node lists and the tree (Korhonen, Lemma 8.5)

First part of the proof of `isReplacedState_valid` (`SBDReplaceValid.lean`). For a state
`S'` with `IsReplacedState S St S' t nodeMap`, it classifies the active nodes and tree edges of
`S'`, proves the fields `te_valid` and `node_dll` of `S'.Valid G`, builds the bijection between
the leaves of `St` and the neighbours of `t`, and proves `IsReplacedGraph` for the tree of `S'`
(so that it is a tree) and that degrees are kept.
-/

@[expose] public section

namespace MinorDecomp

private lemma validDLL_of_eq {head : ℕ} {p1 n1 p2 n2 : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidDLL head p1 n1 cap slots)
    (heq : ∀ s ∈ slots, p2.getD s 0 = p1.getD s 0 ∧ n2.getD s 0 = n1.getD s 0) :
    ValidDLL head p2 n2 cap slots :=
  ⟨⟨h.nodup, h.bounds, h.head_eq,
    fun j hj => by rw [(heq _ (List.getElem_mem (by wr_omega))).2]; exact h.step j hj,
    fun hne => by rw [(heq _ (List.getLast_mem hne)).2]; exact h.last_zero hne⟩,
   fun hne => by rw [(heq _ (List.head_mem hne)).1]; exact h.first_prv hne,
   fun j hj => by rw [(heq _ (List.getElem_mem hj)).1]; exact h.step_prv j hj⟩

private lemma ValidSLL.weaken {head : ℕ} {nxt : List ℕ} {c₁ c₂ : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt c₁ slots) (hle : c₁ ≤ c₂) : ValidSLL head nxt c₂ slots :=
  ⟨h.nodup, fun s hs => ⟨(h.bounds s hs).1, lt_of_lt_of_le (h.bounds s hs).2 hle⟩,
   h.head_eq, h.step, h.last_zero⟩

private lemma validDLL_weaken_bound {head : ℕ} {prv nxt : List ℕ} {c₁ c₂ : ℕ} {slots : List ℕ}
    (h : ValidDLL head prv nxt c₁ slots) (hle : c₁ ≤ c₂) : ValidDLL head prv nxt c₂ slots :=
  ⟨h.toValidSLL.weaken hle, h.first_prv, h.step_prv⟩

private lemma validSLL_eq_slotWalk {hd : ℕ} {nxt : List ℕ} {cap fuel : ℕ} {slots : List ℕ}
    (hsll : ValidSLL hd nxt cap slots) (hcap : cap ≤ fuel) :
    slots = slotWalk nxt fuel hd :=
  slotWalk_eq_of_validSLL hsll hcap

set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the active nodes
of `S'` lie below `S'.nodeNext`. -/
theorem replacedValid_act_lt {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (_ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (_hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ y < S'.capN, S'.nActive.getD y 0 = 1 → y < S'.nodeNext := by
  have hV := hVA.valid
  intro y hy ha
  by_contra hge
  have hy' : y < S.capN := hR.caps.1 ▸ hy
  have ha0 := hR.node_hi y (by wr_omega) hy'
  have hlt0 := hV.active_lt y hy' (ha0.symm.trans ha)
  rw [hR.nodeNext_eq] at hge; wr_omega


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, each active node
of `S'` is an old node of `S` other than `t`, or the image under `nodeMap` of an active internal
node of `St`. -/
theorem replacedValid_act_class {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ y : S'.ActiveNode,
      (y.1 < S.nodeNext ∧ y.1 ≠ t ∧ S.nActive.getD y.1 0 = 1) ∨
      (∃ x < St.nodeNext, St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 ∧
        y.1 = nodeMap.getD x 0 ∧ y.1 = S.nodeNext + countIntNodes St x) := by
  have hact_lt' : ∀ y < S'.capN, S'.nActive.getD y 0 = 1 → y < S'.nodeNext :=
    replacedValid_act_lt hVA ht_cap ht_act ht_deg hVAt hR
  intro y
  have hylt := hact_lt' y.1 y.2.1 y.2.2
  by_cases hlt0 : y.1 < S.nodeNext
  · left
    have hne : y.1 ≠ t := fun h => by have hy2 := y.2.2; rw [h, hR.node_t_deact.1] at hy2; wr_omega
    exact ⟨hlt0, hne, (hR.node_old y.1 hlt0 hne).1.symm.trans y.2.2⟩
  · right
    have hc : y.1 - S.nodeNext < countIntNodes St St.nodeNext := by rw [hR.nodeNext_eq] at hylt; wr_omega
    obtain ⟨x, hx, ha, hl, hcx⟩ := exists_int_of_countIntNodes St St.nodeNext (y.1 - S.nodeNext) hc
    have hnm := (hR.node_new x hx ha hl).1
    exact ⟨x, hx, ha, hl, by rw [hnm, hcx]; wr_omega, by rw [hcx]; wr_omega⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, each active leaf
of `St` corresponds to a half-edge of `t` in `S`. -/
theorem replacedValid_leaf_to_half {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (_hR : IsReplacedState S St S' t nodeMap) :
    ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  intro l hl hlf
  have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
  have hldeg := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
  have heU : St.nLeafEdge.getD l 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ hldeg
  obtain ⟨hU, hhU, hhUe⟩ := List.mem_map.mp (List.mem_toFinset.mp heU)
  have ha := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg hU hhU).2.1
  rw [hhUe] at ha
  exact ⟨heU, ha.symm ▸ hhU, by rw [ha, hhUe]⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, each half-edge
of `t` in `S` corresponds to an active leaf of `St`. -/
theorem replacedValid_half_to_leaf {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (_hR : IsReplacedState S St S' t nodeMap) :
    ∀ hU ∈ S.nodeHalfEdges t,
      ∃ l < St.nodeNext, isLeafNode St l ∧
        St.nLeafEdge.getD l 0 = S.hTorsoE.getD hU 0 ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = hU := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  intro hU hhU
  have heU : S.hTorsoE.getD hU 0 ∈ (S.torsoHGraph t).edges :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨hU, hhU, rfl⟩)
  obtain ⟨xl, hxld, hxle⟩ := hVt.leaf_surj _ heU
  have hxl_lt := hVt.active_lt xl.1 xl.2.1 xl.2.2
  have hxl_flag := (hVt.leaf_flag xl).1.mpr hxld
  have ha := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg hU hhU).2.1
  exact ⟨xl.1, hxl_lt, ⟨hxl_lt, xl.2.2, hxl_flag⟩, hxle, by rw [hxle, ha]⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, each active tree
edge of `S'` is an old tree edge of `S` or a copied internal tree edge of `St`. -/
theorem replacedValid_te_class {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (_hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (_ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (_hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ te, S'.isActiveTE te →
      (te < S.teNext ∧ S.isActiveTE te) ∨
      (∃ te_t < St.teNext, isIntTE St te_t ∧ te = S.teNext + countIntEdges St te_t) := by
  intro te hte
  by_cases hlt : te < S.teNext
  · left
    exact ⟨hlt, hte.1, hlt, (hR.te_old te hlt).1.symm.trans hte.2.2⟩
  · right
    have hc : te - S.teNext < countIntEdges St St.teNext := by have := hte.2.1; rw [hR.teNext_eq] at this; wr_omega
    obtain ⟨te_t, hte_t, hint, hct⟩ := exists_intTE_of_countIntEdges St St.teNext (te - S.teNext) hc
    exact ⟨te_t, hte_t, hint, by rw [hct]; wr_omega⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, a half-edge of
`S` is rewired exactly when it is a half-edge of `t`. -/
theorem replacedValid_rewired_iff {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ h < 2 * S.teNext,
      (∃ l < St.nodeNext, isLeafNode St l ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = h) ↔
      h ∈ S.nodeHalfEdges t := by
  have hleaf_to_hU : ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU :=
    replacedValid_leaf_to_half hVA ht_cap ht_act ht_deg hVAt hR
  have hhU_to_leaf : ∀ hU ∈ S.nodeHalfEdges t,
      ∃ l < St.nodeNext, isLeafNode St l ∧
        St.nLeafEdge.getD l 0 = S.hTorsoE.getD hU 0 ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = hU :=
    replacedValid_half_to_leaf hVA ht_cap ht_act ht_deg hVAt hR
  intro h _
  constructor
  · rintro ⟨l, hl, hlf, rfl⟩; exact (hleaf_to_hU l hl hlf).2.1
  · intro hh; obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf h hh; exact ⟨l, hl, hlf, heq⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the field
`te_valid` of `S'.Valid G`. -/
theorem replacedValid_te_valid {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ te, S'.isActiveTE te →
      S'.hNode.getD (2 * te) 0 < S'.nodeNext ∧ S'.nActive.getD (S'.hNode.getD (2 * te) 0) 0 = 1 ∧
      S'.hNode.getD (2 * te + 1) 0 < S'.nodeNext ∧ S'.nActive.getD (S'.hNode.getD (2 * te + 1) 0) 0 = 1 ∧
      S'.hNode.getD (2 * te) 0 ≠ S'.hNode.getD (2 * te + 1) 0 ∧
      S'.hOpp.getD (2 * te) 0 = 2 * te + 1 ∧ S'.hOpp.getD (2 * te + 1) 0 = 2 * te ∧
      S'.hEdge.getD (2 * te) 0 = te ∧ S'.hEdge.getD (2 * te + 1) 0 = te := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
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
  intro te hte
  rcases hte_class te hte with ⟨hlt, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
  · have hv := hV.te_valid te hactS
    have ho := hR.te_old te hlt
    -- Check each half-edge `h ∈ {2*te, 2*te+1}`: either in `nodeHalfEdges t` (rewired to `≥ S.nodeNext`)
    -- or not (preserved `< S.nodeNext` and `≠ t`)
    have hep : ∀ h, (h = 2 * te ∨ h = 2 * te + 1) →
        (S'.hNode.getD h 0 < S'.nodeNext ∧ S'.nActive.getD (S'.hNode.getD h 0) 0 = 1) ∧
        (h ∈ S.nodeHalfEdges t → S.nodeNext ≤ S'.hNode.getD h 0) ∧
        (h ∉ S.nodeHalfEdges t → S'.hNode.getD h 0 = S.hNode.getD h 0 ∧ S'.hNode.getD h 0 < S.nodeNext) := by
      intro h hh
      have hlt2 : h < 2 * S.teNext := by rcases hh with rfl | rfl <;> wr_omega
      by_cases hmt : h ∈ S.nodeHalfEdges t
      · obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf h hmt
        have hrw := hR.rewired_leaf l hl hlf
        have hlopp := leaf_opp_internal hVt hintEx hlf
        have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
        have hclt := countIntNodes_lt_of_int St hlopp.2.2.2.2.2.2.2.2.1 ⟨hlopp.2.2.2.2.2.2.2.2.2.1, hlopp.2.2.2.2.2.2.2.2.2.2.1⟩
        have hn' : S'.hNode.getD h 0 = S.nodeNext + countIntNodes St (St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0) := by
          rw [← heq, hrw.2.2.2.2, hnm.1]
        refine ⟨⟨by rw [hn', hR.nodeNext_eq]; wr_omega, by rw [hn']; exact hnm.2.1⟩,
          fun _ => by rw [hn']; wr_omega, fun hno => (hno hmt).elim⟩
      · have hpres := hR.old_half_pres h hlt2 fun l hl hlf heq => hmt ((hrew_iff h hlt2).mp ⟨l, hl, hlf, heq⟩)
        have hb_old : S.hNode.getD h 0 < S.nodeNext ∧ S.nActive.getD (S.hNode.getD h 0) 0 = 1 := by
          rcases hh with rfl | rfl
          · exact ⟨hv.1, hv.2.1⟩
          · exact ⟨hv.2.2.1, hv.2.2.2.1⟩
        have hne_t : S.hNode.getD h 0 ≠ t := by
          intro hEq
          apply hmt; refine (hdll_t.2.2.1 h).mpr ⟨⟨?_, ?_⟩, hEq⟩
          · rcases hh with rfl | rfl
            · rw [hv.2.2.2.2.2.2.2.1]; exact hactS
            · rw [hv.2.2.2.2.2.2.2.2]; exact hactS
          · rcases hh with rfl | rfl
            · exact Or.inl (by rw [hv.2.2.2.2.2.2.2.1])
            · exact Or.inr (by rw [hv.2.2.2.2.2.2.2.2])
        refine ⟨⟨by rw [hpres.1, hR.nodeNext_eq]; wr_omega,
          by rw [hpres.1, (hR.node_old _ hb_old.1 hne_t).1]; exact hb_old.2⟩,
          fun hm => (hmt hm).elim, fun _ => ⟨hpres.1, by rw [hpres.1]; exact hb_old.1⟩⟩
    have h0 := hep (2 * te) (Or.inl rfl)
    have h1 := hep (2 * te + 1) (Or.inr rfl)
    have hne_ep : S'.hNode.getD (2 * te) 0 ≠ S'.hNode.getD (2 * te + 1) 0 := by
      by_cases hm0 : 2 * te ∈ S.nodeHalfEdges t
      · have hm1 : 2 * te + 1 ∉ S.nodeHalfEdges t := fun hm1 =>
          hv.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm0).2.trans ((hdll_t.2.2.1 _).mp hm1).2.symm)
        have := h0.2.1 hm0; have := (h1.2.2 hm1).2; wr_omega
      · by_cases hm1 : 2 * te + 1 ∈ S.nodeHalfEdges t
        · have := (h0.2.2 hm0).2; have := h1.2.1 hm1; wr_omega
        · rw [(h0.2.2 hm0).1, (h1.2.2 hm1).1]; exact hv.2.2.2.2.1
    exact ⟨h0.1.1, h0.1.2, h1.1.1, h1.1.2, hne_ep,
      ho.2.2.2.1.trans hv.2.2.2.2.2.1, ho.2.2.2.2.1.trans hv.2.2.2.2.2.2.1,
      ho.2.2.2.2.2.1.trans hv.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.trans hv.2.2.2.2.2.2.2.2⟩
  · have hv := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
    have htn := hR.te_new te_t hint.2.1 hint
    have hnm0 := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
    have hnm1 := hR.node_new _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
    have hc0 := countIntNodes_lt_of_int St hv.1 ⟨hv.2.1, hint.2.2.2.1⟩
    have hc1 := countIntNodes_lt_of_int St hv.2.2.1 ⟨hv.2.2.2.1, hint.2.2.2.2⟩
    have hne_ep : S'.hNode.getD (2 * (S.teNext + countIntEdges St te_t)) 0 ≠
        S'.hNode.getD (2 * (S.teNext + countIntEdges St te_t) + 1) 0 := by
      rw [htn.2.1, htn.2.2.1, hnm0.1, hnm1.1]
      intro heq
      exact hv.2.2.2.2.1 (countIntNodes_inj hv.2.1 hint.2.2.2.1 hv.2.2.2.1 hint.2.2.2.2 (by wr_omega))
    refine ⟨by rw [htn.2.1, hnm0.1, hR.nodeNext_eq]; wr_omega,
      by rw [htn.2.1, hnm0.1]; exact hnm0.2.1,
      by rw [htn.2.2.1, hnm1.1, hR.nodeNext_eq]; wr_omega,
      by rw [htn.2.2.1, hnm1.1]; exact hnm1.2.1,
      hne_ep, htn.2.2.2.1, htn.2.2.2.2.1, htn.2.2.2.2.2.1, htn.2.2.2.2.2.2.1⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the field
`node_dll` of `S'.Valid G`. -/
theorem replacedValid_node_dll {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ y < S'.capN, S'.nActive.getD y 0 = 1 →
      ValidDLL (S'.nEdgeHead.getD y 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges y) ∧
      (S'.nodeHalfEdges y).length = S'.nDeg.getD y 0 ∧
      (∀ h, h ∈ S'.nodeHalfEdges y ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = y) ∧
      (∀ h₁ ∈ S'.nodeHalfEdges y, ∀ h₂ ∈ S'.nodeHalfEdges y,
        S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂) := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hact_class : ∀ y : S'.ActiveNode,
      (y.1 < S.nodeNext ∧ y.1 ≠ t ∧ S.nActive.getD y.1 0 = 1) ∨
      (∃ x < St.nodeNext, St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 ∧
        y.1 = nodeMap.getD x 0 ∧ y.1 = S.nodeNext + countIntNodes St x) :=
    replacedValid_act_class hVA ht_cap ht_act ht_deg hVAt hR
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
  intro y hy ha
  rcases hact_class ⟨y, hy, ha⟩ with ⟨hylt, hyne, haS⟩ | ⟨x, hx, haX, hlX, rfl, hxeq⟩
  · -- Old node `y < S.nodeNext`, `y ≠ t`: its DLL is unchanged!
    have hy_cap : y < S.capN := hR.caps.1 ▸ hy
    have hdllY := hV.node_dll y hy_cap haS
    have hno_rew : ∀ h ∈ S.nodeHalfEdges y,
        ∀ l < St.nodeNext, isLeafNode St l → S.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h := by
      intro h hh l hl hlf heq
      have hht := (hleaf_to_hU l hl hlf).2.1
      rw [heq] at hht
      exact hyne (((hdllY.2.2.1 h).mp hh).2.symm.trans ((hdll_t.2.2.1 h).mp hht).2)
    have hvalid : ValidDLL (S'.nEdgeHead.getD y 0) S'.hPrev S'.hNext (2 * S'.teNext) (S.nodeHalfEdges y) := by
      rw [(hR.node_old y hylt hyne).2.2.2.2.2.2]
      refine validDLL_of_eq (validDLL_weaken_bound hdllY.1 (by rw [hR.teNext_eq]; wr_omega)) fun s hs => ?_
      have hp := hR.old_half_pres s (hdllY.1.bounds s hs).2 (hno_rew s hs)
      exact ⟨hp.2.2.1, hp.2.2.2⟩
    have hhe_eq : S'.nodeHalfEdges y = S.nodeHalfEdges y :=
      (validSLL_eq_slotWalk (hvalid.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    rw [hhe_eq]
    refine ⟨hvalid, hdllY.2.1.trans (hR.node_old y hylt hyne).2.2.2.1.symm, ?_, ?_⟩
    · intro h
      constructor
      · intro hh
        have hact := (hdllY.2.2.1 h).mp hh
        have hhb := hdllY.1.bounds h hh
        have hp := hR.old_half_pres h hhb.2 (hno_rew h hh)
        wr_set te := S.hEdge.getD h 0
        have hte_lt : te < S.teNext := hact.1.1.2.1
        have hho := hR.te_old te hte_lt
        have hhe' : S'.hEdge.getD h 0 = te := by
          rcases hact.1.2 with h2 | h2
          · rw [h2]; exact hho.2.2.2.2.2.1.trans (by rw [← h2])
          · rw [h2]; exact hho.2.2.2.2.2.2.trans (by rw [← h2])
        exact ⟨⟨⟨by rw [hhe']; exact hact.1.1.1, by rw [hhe', hR.teNext_eq]; wr_omega, by rw [hhe', hho.1]; exact hact.1.1.2.2⟩,
          by rw [hhe']; exact hact.1.2⟩, hp.1.trans hact.2⟩
      · rintro ⟨⟨hte', h2'⟩, hnd'⟩
        rcases hte_class (S'.hEdge.getD h 0) hte' with ⟨hlt_te, hactS_te⟩ | ⟨te_t, hte_t, hint, hte_eq⟩
        · have hlt2 : h < 2 * S.teNext := by rcases h2' with h2' | h2' <;> wr_omega
          have hnot_t : h ∉ S.nodeHalfEdges t := by
            intro hmt
            obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf h hmt
            have hrw := hR.rewired_leaf l hl hlf
            have hlopp := leaf_opp_internal hVt hintEx hlf
            have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
            have hge : S'.hNode.getD h 0 = S.nodeNext + countIntNodes St (St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0) := by
              rw [← heq, hrw.2.2.2.2, hnm.1]
            dsimp only at hylt; rw [hnd'] at hge; wr_omega
          have hp := hR.old_half_pres h hlt2 fun l hl hlf heq => hnot_t ((hrew_iff h hlt2).mp ⟨l, hl, hlf, heq⟩)
          have hho := hR.te_old (S'.hEdge.getD h 0) hlt_te
          have hheS : S.hEdge.getD h 0 = S'.hEdge.getD h 0 := by
            rcases h2' with h2' | h2'
            · have := hho.2.2.2.2.2.1; rw [← h2'] at this; exact this.symm
            · have := hho.2.2.2.2.2.2; rw [← h2'] at this; exact this.symm
          exact (hdllY.2.2.1 h).mpr ⟨⟨hheS.symm ▸ hactS_te, hheS.symm ▸ h2'⟩, hp.1.symm.trans hnd'⟩
        · -- New internal half-edge has `hNode ≥ S.nodeNext`, impossible since `y < S.nodeNext`!
          have htn := hR.te_new te_t hte_t hint
          have hv := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
          dsimp only at hylt
          rcases h2' with h2' | h2'
          · rw [hte_eq] at h2'
            have hnm := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
            rw [h2', htn.2.1, hnm.1] at hnd'; wr_omega
          · rw [hte_eq] at h2'
            have hnm := hR.node_new _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
            rw [h2', htn.2.2.1, hnm.1] at hnd'; wr_omega
    · -- Neighbor uniqueness for `y < S.nodeNext`: if `h₁ ≠ h₂ ∈ S.nodeHalfEdges y`, their opposite
      -- nodes in `S` were distinct; at most one could have been `t` (in which case it rewired to
      -- `≥ S.nodeNext`, while the other stays `< S.nodeNext`!).
      intro h₁ hh₁ h₂ hh₂ heq_opp
      have hopp_rel : ∀ h ∈ S.nodeHalfEdges y,
          S'.hOpp.getD h 0 = S.hOpp.getD h 0 ∧
          (S.hOpp.getD h 0 ∈ S.nodeHalfEdges t → S.nodeNext ≤ S'.hNode.getD (S'.hOpp.getD h 0) 0) ∧
          (S.hOpp.getD h 0 ∉ S.nodeHalfEdges t →
            S'.hNode.getD (S'.hOpp.getD h 0) 0 = S.hNode.getD (S.hOpp.getD h 0) 0 ∧
            S'.hNode.getD (S'.hOpp.getD h 0) 0 < S.nodeNext) := by
        intro h hh
        have hact := (hdllY.2.2.1 h).mp hh
        have hv := hV.te_valid _ hact.1.1
        have ho := hR.te_old _ hact.1.1.2.1
        have hop : S'.hOpp.getD h 0 = S.hOpp.getD h 0 := by
          rcases hact.1.2 with h2 | h2
          · rw [h2]; exact ho.2.2.2.1.trans (by rw [← h2])
          · rw [h2]; exact ho.2.2.2.2.1.trans (by rw [← h2])
        have hop_lt : S.hOpp.getD h 0 < 2 * S.teNext := by
          rcases hact.1.2 with h2 | h2
          · rw [h2, hv.2.2.2.2.2.1]; have := hact.1.1.2.1; wr_omega
          · rw [h2, hv.2.2.2.2.2.2.1]; have := hact.1.1.2.1; wr_omega
        refine ⟨hop, fun hmt => ?_, fun hnt => ?_⟩
        · obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf _ hmt
          have hrw := hR.rewired_leaf l hl hlf
          have hlopp := leaf_opp_internal hVt hintEx hlf
          have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
          rw [hop, ← heq, hrw.2.2.2.2, hnm.1]; wr_omega
        · have hp := hR.old_half_pres _ hop_lt fun l hl hlf heq => hnt ((hrew_iff _ hop_lt).mp ⟨l, hl, hlf, heq⟩)
          have hlt_old : S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext := by
            rcases hact.1.2 with h2 | h2
            · rw [h2, hv.2.2.2.2.2.1]; exact hv.2.2.1
            · rw [h2, hv.2.2.2.2.2.2.1]; exact hv.1
          rw [hop, hp.1]; exact ⟨rfl, hlt_old⟩
      have hr1 := hopp_rel h₁ hh₁
      have hr2 := hopp_rel h₂ hh₂
      by_cases hm1 : S.hOpp.getD h₁ 0 ∈ S.nodeHalfEdges t
      · by_cases hm2 : S.hOpp.getD h₂ 0 ∈ S.nodeHalfEdges t
        · exact hdllY.2.2.2 h₁ hh₁ h₂ hh₂ (((hdll_t.2.2.1 _).mp hm1).2.trans ((hdll_t.2.2.1 _).mp hm2).2.symm)
        · have := hr1.2.1 hm1; have := (hr2.2.2 hm2).2; wr_omega
      · by_cases hm2 : S.hOpp.getD h₂ 0 ∈ S.nodeHalfEdges t
        · have := (hr1.2.2 hm1).2; have := hr2.2.1 hm2; wr_omega
        · exact hdllY.2.2.2 h₁ hh₁ h₂ hh₂ ((hr1.2.2 hm1).1.symm.trans (heq_opp.trans (hr2.2.2 hm2).1))
  · -- New internal node `nodeMap[x]`: use `hR.new_dll`!
    obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x hx haX hlX
    have hhe_eq : S'.nodeHalfEdges (nodeMap.getD x 0) = slots :=
      (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    rw [hhe_eq]
    have hx_cap : x < St.capN := lt_of_lt_of_le hx hVt.nodeNext_le
    have hdllSt := hVt.node_dll x hx_cap haX
    -- Bijection between `St.nodeHalfEdges x` and `slots` (giving exact length `= St.nDeg[x] = S'.nDeg[nodeMap[x]]`!)
    let mapH : ℕ → ℕ := fun hSt =>
      let te := St.hEdge.getD hSt 0
      if isIntTE St te then
        if hSt = 2 * te then 2 * (S.teNext + countIntEdges St te)
        else 2 * (S.teNext + countIntEdges St te) + 1
      else
        let l := St.hNode.getD (St.hOpp.getD hSt 0) 0
        S.eToH.getD (St.nLeafEdge.getD l 0) 0
    have hmap_mem : ∀ hSt ∈ St.nodeHalfEdges x, mapH hSt ∈ slots := by
      intro hSt hhSt
      have hact := (hdllSt.2.2.1 hSt).mp hhSt
      wr_set te := St.hEdge.getD hSt 0
      have hv := hVt.te_valid te hact.1.1
      rw [hiffX]
      by_cases hint : isIntTE St te
      · left; refine ⟨te, hact.1.1.2.1, hint, ?_⟩
        dsimp only [mapH]; rw [ite_eq_left hint]
        rcases hact.1.2 with h2 | h2
        · rw [ite_eq_left h2]; left
          exact ⟨(congrArg (fun k => St.hNode.getD k 0) h2).symm.trans hact.2, rfl⟩
        · have hne : hSt ≠ 2 * te := by wr_omega
          rw [ite_eq_right hne]; right
          exact ⟨(congrArg (fun k => St.hNode.getD k 0) h2).symm.trans hact.2, rfl⟩
      · -- Not an internal edge, and endpoint `x` has `nIsLeaf = 0`, so opposite endpoint `l` is a leaf!
        right
        dsimp only [mapH]; rw [ite_eq_right hint]
        wr_set l := St.hNode.getD (St.hOpp.getD hSt 0) 0
        have hl_info : l < St.nodeNext ∧ St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1 := by
          rcases hact.1.2 with h2 | h2
          · have hx0 : St.hNode.getD (2 * te) 0 = x := (congrArg (fun k => St.hNode.getD k 0) h2).symm.trans hact.2
            have hl_eq : l = St.hNode.getD (2 * te + 1) 0 := by
              dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.1]
            have h01 := (hVt.leaf_flag ⟨l, lt_of_lt_of_le (hl_eq ▸ hv.2.2.1) hVt.nodeNext_le, hl_eq ▸ hv.2.2.2.1⟩).2
            dsimp only at h01
            have hne0 : St.nIsLeaf.getD l 0 ≠ 0 := fun h0 =>
              hint ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hx0 ▸ hlX, hl_eq ▸ h0⟩
            exact ⟨hl_eq ▸ hv.2.2.1, hl_eq ▸ hv.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
          · have hx1 : St.hNode.getD (2 * te + 1) 0 = x := (congrArg (fun k => St.hNode.getD k 0) h2).symm.trans hact.2
            have hl_eq : l = St.hNode.getD (2 * te) 0 := by
              dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.2.1]
            have h01 := (hVt.leaf_flag ⟨l, lt_of_lt_of_le (hl_eq ▸ hv.1) hVt.nodeNext_le, hl_eq ▸ hv.2.1⟩).2
            dsimp only at h01
            have hne0 : St.nIsLeaf.getD l 0 ≠ 0 := fun h0 =>
              hint ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hl_eq ▸ h0, hx1 ▸ hlX⟩
            exact ⟨hl_eq ▸ hv.1, hl_eq ▸ hv.2.1, by rcases h01 with h | h <;> wr_omega⟩
        have hlopp := leaf_opp_internal hVt hintEx hl_info
        -- Since `l` has degree 1, its unique half-edge `St.nEdgeHead[l]` must equal `St.hOpp[hSt]`!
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
            · rcases hact.1.2 with h2 | h2
              · rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]; exact hact.1.1
              · rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]; exact hact.1.1
            · rcases hact.1.2 with h2 | h2
              · right; rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]
              · left; rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]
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
          rcases hact.1.2 with h2 | h2
          · rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, h2]
          · rw [congrArg (fun k => St.hOpp.getD k 0) h2, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.1, h2]
        exact ⟨l, hl_info.1, hl_info, by rw [hopp_eq, hopp_opp, hact.2], rfl⟩
    have hmap_surj : ∀ h ∈ slots, ∃ hSt ∈ St.nodeHalfEdges x, mapH hSt = h := by
      intro h hh
      rcases (hiffX h).mp hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩
      · have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
        rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
        · have hm : 2 * te ∈ St.nodeHalfEdges x := (hdllSt.2.2.1 _).mpr
            ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩
          refine ⟨2 * te, hm, ?_⟩
          dsimp only [mapH]; rw [hv.2.2.2.2.2.2.2.1, ite_eq_left hint, ite_eq_left rfl]
        · have hm : 2 * te + 1 ∈ St.nodeHalfEdges x := (hdllSt.2.2.1 _).mpr
            ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩
          refine ⟨2 * te + 1, hm, ?_⟩
          dsimp only [mapH]; rw [hv.2.2.2.2.2.2.2.2, ite_eq_left hint, ite_eq_right (by wr_omega)]
      · have hlopp := leaf_opp_internal hVt hintEx hlf
        wr_set hV := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
        have hm : hV ∈ St.nodeHalfEdges x := hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2
        have hnot_int : ¬ isIntTE St (St.hEdge.getD hV 0) := by
          intro hint
          have hv := hVt.te_valid (St.hEdge.getD hV 0) ⟨hint.1, hint.2.1, hint.2.2.1⟩
          have hact := (hdllSt.2.2.1 hV).mp hm
          rcases hact.1.2 with h2 | h2
          · have h0 : St.hNode.getD (2 * St.hEdge.getD hV 0 + 1) 0 = l := by
              rw [← hv.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) h2, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]
            have h1 := hint.2.2.2.2; rw [h0] at h1; have := hlf.2.2; wr_omega
          · have h0 : St.hNode.getD (2 * St.hEdge.getD hV 0) 0 = l := by
              rw [← hv.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) h2, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]
            have h1 := hint.2.2.2.1; rw [h0] at h1; have := hlf.2.2; wr_omega
        refine ⟨hV, hm, ?_⟩
        dsimp only [mapH]; rw [ite_eq_right hnot_int, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]
    have hmap_inj : Set.InjOn mapH (St.nodeHalfEdges x).toFinset := by
      intro h1 hh1 h2 hh2 heq
      rw [Finset.mem_coe, List.mem_toFinset] at hh1 hh2
      have ha1 := (hdllSt.2.2.1 h1).mp hh1
      have ha2 := (hdllSt.2.2.1 h2).mp hh2
      by_cases hi1 : isIntTE St (St.hEdge.getD h1 0) <;> by_cases hi2 : isIntTE St (St.hEdge.getD h2 0)
      · dsimp only [mapH] at heq; rw [ite_eq_left hi1, ite_eq_left hi2] at heq
        have hce : countIntEdges St (St.hEdge.getD h1 0) = countIntEdges St (St.hEdge.getD h2 0) := by
          split_ifs at heq <;> wr_omega
        have hte_eq : St.hEdge.getD h1 0 = St.hEdge.getD h2 0 := by
          rcases lt_trichotomy (St.hEdge.getD h1 0) (St.hEdge.getD h2 0) with hlt | hE | hgt
          · have := countIntEdges_lt St hlt hi1; wr_omega
          · exact hE
          · have := countIntEdges_lt St hgt hi2; wr_omega
        split_ifs at heq with g1 g2 g2
        · rw [g1, g2, hte_eq]
        · wr_omega
        · wr_omega
        · rcases ha1.1.2 with c1 | c1
          · exact (g1 c1).elim
          · rcases ha2.1.2 with c2 | c2
            · exact (g2 c2).elim
            · rw [c1, c2, hte_eq]
      · have hm2 := hmap_mem h2 hh2
        dsimp only [mapH] at heq; rw [ite_eq_left hi1, ite_eq_right hi2] at heq
        -- LHS `≥ 2 * S.teNext`, RHS `< 2 * S.teNext`!
        have hlt2 : mapH h2 < 2 * S.teNext := by
          dsimp only [mapH]; rw [ite_eq_right hi2]
          have hne := (hiffX (mapH h2)).mp hm2
          rcases hne with ⟨te, _, _, hdir⟩ | ⟨l, hl, hlf, _, heq2⟩
          · -- `mapH h2` is an `eToH` of a leaf edge, which is in `S.nodeHalfEdges t` so `< 2 * S.teNext`
            exfalso
            have hlt_opp : St.hNode.getD (St.hOpp.getD h2 0) 0 < St.nodeNext := by
              have hv := hVt.te_valid _ ha2.1.1
              rcases ha2.1.2 with c | c
              · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]; exact hv.2.2.1
              · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]; exact hv.1
            have hact_opp : St.nActive.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 = 1 := by
              have hv := hVt.te_valid _ ha2.1.1
              rcases ha2.1.2 with c | c
              · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]; exact hv.2.2.2.1
              · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]; exact hv.2.1
            have hl_opp : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 = 1 := by
              have hv := hVt.te_valid _ ha2.1.1
              have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hlt_opp hVt.nodeNext_le, hact_opp⟩).2
              dsimp only at h01
              have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 ≠ 0 := fun h0 => by
                rcases ha2.1.2 with c | c
                · have hx0 : St.hNode.getD (2 * St.hEdge.getD h2 0) 0 = x := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha2.2
                  have hl1 : St.hNode.getD (2 * St.hEdge.getD h2 0 + 1) 0 = St.hNode.getD (St.hOpp.getD h2 0) 0 := by
                    rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]
                  exact hi2 ⟨ha2.1.1.1, ha2.1.1.2.1, ha2.1.1.2.2, hx0 ▸ hlX, hl1 ▸ h0⟩
                · have hx1 : St.hNode.getD (2 * St.hEdge.getD h2 0 + 1) 0 = x := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha2.2
                  have hl0 : St.hNode.getD (2 * St.hEdge.getD h2 0) 0 = St.hNode.getD (St.hOpp.getD h2 0) 0 := by
                    rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]
                  exact hi2 ⟨ha2.1.1.1, ha2.1.1.2.1, ha2.1.1.2.2, hl0 ▸ h0, hx1 ▸ hlX⟩
              rcases h01 with h | h <;> wr_omega
            have hmem_t := (hleaf_to_hU _ hlt_opp ⟨hlt_opp, hact_opp, hl_opp⟩).2.1
            have hb_t := (hdll_t.1.bounds _ hmem_t).2
            dsimp only [mapH] at hdir; rw [ite_eq_right hi2] at hdir
            rcases hdir with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> wr_omega
          · dsimp only [mapH] at heq2; rw [ite_eq_right hi2] at heq2; rw [heq2]; exact (hdll_t.1.bounds _ (hleaf_to_hU l hl hlf).2.1).2
        dsimp only [mapH] at hlt2; rw [ite_eq_right hi2] at hlt2
        split_ifs at heq <;> wr_omega
      · -- Symmetric to previous case
        dsimp only [mapH] at heq; rw [ite_eq_right hi1, ite_eq_left hi2] at heq
        have hv := hVt.te_valid _ ha1.1.1
        have hlt_opp : St.hNode.getD (St.hOpp.getD h1 0) 0 < St.nodeNext := by
          rcases ha1.1.2 with c | c
          · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]; exact hv.2.2.1
          · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]; exact hv.1
        have hact_opp : St.nActive.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 = 1 := by
          rcases ha1.1.2 with c | c
          · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]; exact hv.2.2.2.1
          · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]; exact hv.2.1
        have hl_opp : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 = 1 := by
          have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hlt_opp hVt.nodeNext_le, hact_opp⟩).2
          dsimp only at h01
          have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 ≠ 0 := fun h0 => by
            rcases ha1.1.2 with c | c
            · have hx0 : St.hNode.getD (2 * St.hEdge.getD h1 0) 0 = x := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha1.2
              have hl1 : St.hNode.getD (2 * St.hEdge.getD h1 0 + 1) 0 = St.hNode.getD (St.hOpp.getD h1 0) 0 := by
                rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]
              exact hi1 ⟨ha1.1.1.1, ha1.1.1.2.1, ha1.1.1.2.2, hx0 ▸ hlX, hl1 ▸ h0⟩
            · have hx1 : St.hNode.getD (2 * St.hEdge.getD h1 0 + 1) 0 = x := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha1.2
              have hl0 : St.hNode.getD (2 * St.hEdge.getD h1 0) 0 = St.hNode.getD (St.hOpp.getD h1 0) 0 := by
                rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]
              exact hi1 ⟨ha1.1.1.1, ha1.1.1.2.1, ha1.1.1.2.2, hl0 ▸ h0, hx1 ▸ hlX⟩
          rcases h01 with h | h <;> wr_omega
        have hb_t := (hdll_t.1.bounds _ (hleaf_to_hU _ hlt_opp ⟨hlt_opp, hact_opp, hl_opp⟩).2.1).2
        split_ifs at heq <;> wr_omega
      · -- Both non-internal: both opposite nodes are leaves, and `S.eToH[St.nLeafEdge[l1]] = S.eToH[St.nLeafEdge[l2]]`
        dsimp only [mapH] at heq; rw [ite_eq_right hi1, ite_eq_right hi2] at heq
        have getLeaf : ∀ h', h' ∈ St.nodeHalfEdges x → ¬ isIntTE St (St.hEdge.getD h' 0) →
            isLeafNode St (St.hNode.getD (St.hOpp.getD h' 0) 0) := by
          intro h' hh' hi'
          have ha' := (hdllSt.2.2.1 h').mp hh'
          have hv := hVt.te_valid _ ha'.1.1
          have hlt_o : St.hNode.getD (St.hOpp.getD h' 0) 0 < St.nodeNext := by
            rcases ha'.1.2 with c | c
            · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]; exact hv.2.2.1
            · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]; exact hv.1
          have hact_o : St.nActive.getD (St.hNode.getD (St.hOpp.getD h' 0) 0) 0 = 1 := by
            rcases ha'.1.2 with c | c
            · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]; exact hv.2.2.2.1
            · rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]; exact hv.2.1
          have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hlt_o hVt.nodeNext_le, hact_o⟩).2
          dsimp only at h01
          have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h' 0) 0) 0 ≠ 0 := fun h0 => by
            rcases ha'.1.2 with c | c
            · have hx0 : St.hNode.getD (2 * St.hEdge.getD h' 0) 0 = x := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha'.2
              have hl1 : St.hNode.getD (2 * St.hEdge.getD h' 0 + 1) 0 = St.hNode.getD (St.hOpp.getD h' 0) 0 := by
                rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]
              exact hi' ⟨ha'.1.1.1, ha'.1.1.2.1, ha'.1.1.2.2, hx0 ▸ hlX, hl1 ▸ h0⟩
            · have hx1 : St.hNode.getD (2 * St.hEdge.getD h' 0 + 1) 0 = x := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha'.2
              have hl0 : St.hNode.getD (2 * St.hEdge.getD h' 0) 0 = St.hNode.getD (St.hOpp.getD h' 0) 0 := by
                rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]
              exact hi' ⟨ha'.1.1.1, ha'.1.1.2.1, ha'.1.1.2.2, hl0 ▸ h0, hx1 ▸ hlX⟩
          exact ⟨hlt_o, hact_o, by rcases h01 with h | h <;> wr_omega⟩
        have hl1 := getLeaf h1 hh1 hi1
        have hl2 := getLeaf h2 hh2 hi2
        have hu1 := hleaf_to_hU _ hl1.1 hl1
        have hu2 := hleaf_to_hU _ hl2.1 hl2
        have he_eq : St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 =
            St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 := by
          rw [← hu1.2.2, heq, hu2.2.2]
        have hl_eq : St.hNode.getD (St.hOpp.getD h1 0) 0 = St.hNode.getD (St.hOpp.getD h2 0) 0 := by
          have hd1 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hl1.1 hVt.nodeNext_le, hl1.2.1⟩).1.mp hl1.2.2
          have hd2 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hl2.1 hVt.nodeNext_le, hl2.2.1⟩).1.mp hl2.2.2
          exact congrArg Subtype.val (hVt.leaf_inj _ _ hd1 hd2 he_eq)
        exact hdllSt.2.2.2 h1 hh1 h2 hh2 hl_eq
    have hlen_eq : slots.length = S'.nDeg.getD (nodeMap.getD x 0) 0 := by
      have hset : (St.nodeHalfEdges x).toFinset.image mapH = slots.toFinset := by
        ext h; simp only [Finset.mem_image, List.mem_toFinset]
        exact ⟨fun ⟨hSt, hhSt, hEq⟩ => hEq ▸ hmap_mem hSt hhSt, hmap_surj h⟩
      rw [← List.toFinset_card_of_nodup hdllX.nodup, ← hset,
        Finset.card_image_of_injOn hmap_inj, List.toFinset_card_of_nodup hdllSt.1.nodup,
        hdllSt.2.1, (hR.node_new x hx haX hlX).1, (hR.node_new x hx haX hlX).2.2.2.1]
    refine ⟨hdllX, hlen_eq, ?_, ?_⟩
    · intro h
      rw [hiffX]
      constructor
      · rintro (⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩)
        · have htn := hR.te_new te hte hint
          have hte' : S'.isActiveTE (S.teNext + countIntEdges St te) :=
            ⟨by have := hV.teNext_pos; wr_omega,
             by rw [hR.teNext_eq]; have := countIntEdges_lt St hte hint; wr_omega, htn.1⟩
          rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
          · exact ⟨⟨htn.2.2.2.2.2.1.symm ▸ hte', Or.inl (by rw [htn.2.2.2.2.2.1])⟩, by rw [htn.2.1, hx0]⟩
          · exact ⟨⟨htn.2.2.2.2.2.2.1.symm ▸ hte', Or.inr (by rw [htn.2.2.2.2.2.2.1])⟩, by rw [htn.2.2.1, hx1]⟩
        · have hu := hleaf_to_hU l hl hlf
          have hact := (hdll_t.2.2.1 _).mp hu.2.1
          have ho := hR.te_old _ hact.1.1.2.1
          have hrw := hR.rewired_leaf l hl hlf
          have hhe' : S'.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 =
              S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 := by
            rcases hact.1.2 with h2 | h2
            · rw [h2]; exact ho.2.2.2.2.2.1.trans (by rw [← h2])
            · rw [h2]; exact ho.2.2.2.2.2.2.trans (by rw [← h2])
          exact ⟨⟨⟨by rw [hhe']; exact hact.1.1.1, by rw [hhe', hR.teNext_eq]; have := hact.1.1.2.1; wr_omega,
            by rw [hhe', ho.1]; exact hact.1.1.2.2⟩, by rw [hhe']; exact hact.1.2⟩,
            by rw [hrw.2.2.2.2, hxv]⟩
      · rintro ⟨⟨hte', h2'⟩, hnd'⟩
        rcases hte_class (S'.hEdge.getD h 0) hte' with ⟨hlt_te, hactS_te⟩ | ⟨te_t, hte_t, hint, hte_eq⟩
        · right
          have hlt2 : h < 2 * S.teNext := by rcases h2' with h2' | h2' <;> wr_omega
          have hmt : h ∈ S.nodeHalfEdges t := by
            by_contra hnt
            have hp := hR.old_half_pres h hlt2 fun l hl hlf heq => hnt ((hrew_iff h hlt2).mp ⟨l, hl, hlf, heq⟩)
            have hv := hV.te_valid _ hactS_te
            have hlt0 : S.hNode.getD h 0 < S.nodeNext := by
              rcases h2' with h2' | h2'
              · rw [h2']; exact hv.1
              · rw [h2']; exact hv.2.2.1
            rw [hp.1, (hR.node_new x hx haX hlX).1] at hnd'; wr_omega
          obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf h hmt
          have hrw := hR.rewired_leaf l hl hlf
          have hlopp := leaf_opp_internal hVt hintEx hlf
          have hnmV := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
          have hnmX := hR.node_new x hx haX hlX
          have hxv : St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0 = x := by
            have h1 : nodeMap.getD (St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0) 0 = nodeMap.getD x 0 := by
              rw [← hrw.2.2.2.2, heq, hnd']
            rw [hnmV.1, hnmX.1] at h1
            exact countIntNodes_inj hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 haX hlX (by wr_omega)
          exact ⟨l, hl, hlf, hxv, heq.symm⟩
        · left
          have htn := hR.te_new te_t hte_t hint
          have hv := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
          have hnmX := hR.node_new x hx haX hlX
          refine ⟨te_t, hte_t, hint, ?_⟩
          rcases h2' with h2' | h2'
          · rw [hte_eq] at h2'; left
            have hnm0 := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
            have hx0 : St.hNode.getD (2 * te_t) 0 = x := by
              rw [h2', htn.2.1, hnm0.1, hnmX.1] at hnd'
              exact countIntNodes_inj hv.2.1 hint.2.2.2.1 haX hlX (by wr_omega)
            exact ⟨hx0, h2'⟩
          · rw [hte_eq] at h2'; right
            have hnm1 := hR.node_new _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
            have hx1 : St.hNode.getD (2 * te_t + 1) 0 = x := by
              rw [h2', htn.2.2.1, hnm1.1, hnmX.1] at hnd'
              exact countIntNodes_inj hv.2.2.2.1 hint.2.2.2.2 haX hlX (by wr_omega)
            exact ⟨hx1, h2'⟩
    · -- Neighbor uniqueness for `nodeMap[x]`: internal half-edges go to `≥ S.nodeNext` (injective via `nodeMap`),
      -- rewired half-edges go to `< S.nodeNext` (injective via `hdll_t.2.2.2`).
      intro h₁ hh₁ h₂ hh₂ heq_opp
      have hopp_int : ∀ te < St.teNext, isIntTE St te →
          ∀ h, ((St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te)) ∨
                (St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te) + 1)) →
          ∃ y_st < St.nodeNext, St.nActive.getD y_st 0 = 1 ∧ St.nIsLeaf.getD y_st 0 = 0 ∧
            S'.hNode.getD (S'.hOpp.getD h 0) 0 = S.nodeNext + countIntNodes St y_st ∧
            ((St.hNode.getD (2 * te) 0 = x ∧ y_st = St.hNode.getD (2 * te + 1) 0) ∨
             (St.hNode.getD (2 * te + 1) 0 = x ∧ y_st = St.hNode.getD (2 * te) 0)) := by
        intro te hte hint h hdir
        have htn := hR.te_new te hte hint
        have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
        rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
        · have hnm := hR.node_new _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
          exact ⟨_, hv.2.2.1, hv.2.2.2.1, hint.2.2.2.2, by rw [htn.2.2.2.1, htn.2.2.1, hnm.1], Or.inl ⟨hx0, rfl⟩⟩
        · have hnm := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
          exact ⟨_, hv.1, hv.2.1, hint.2.2.2.1, by rw [htn.2.2.2.2.1, htn.2.1, hnm.1], Or.inr ⟨hx1, rfl⟩⟩
      have hopp_rew : ∀ l < St.nodeNext, isLeafNode St l →
          let h := S.eToH.getD (St.nLeafEdge.getD l 0) 0
          S'.hNode.getD (S'.hOpp.getD h 0) 0 = S.hNode.getD (S.hOpp.getD h 0) 0 ∧
          S'.hNode.getD (S'.hOpp.getD h 0) 0 < S.nodeNext := by
        intro l hl hlf
        have hu := hleaf_to_hU l hl hlf
        have hact := (hdll_t.2.2.1 _).mp hu.2.1
        have hv := hV.te_valid _ hact.1.1
        have ho := hR.te_old _ hact.1.1.2.1
        have hop : S'.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 =
            S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 := by
          rcases hact.1.2 with c | c
          · rw [c]; exact ho.2.2.2.1.trans (by rw [← c])
          · rw [c]; exact ho.2.2.2.2.1.trans (by rw [← c])
        have hop_lt : S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 < 2 * S.teNext := by
          rcases hact.1.2 with c | c
          · rw [c, hv.2.2.2.2.2.1]; have := hact.1.1.2.1; wr_omega
          · rw [c, hv.2.2.2.2.2.2.1]; have := hact.1.1.2.1; wr_omega
        have hop_nt : S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 ∉ S.nodeHalfEdges t := by
          intro hm
          have h1 := hact.2; have h2 := ((hdll_t.2.2.1 _).mp hm).2
          rcases hact.1.2 with c | c
          · rw [c, hv.2.2.2.2.2.1] at h2; rw [c] at h1; exact hv.2.2.2.2.1 (h1.trans h2.symm)
          · rw [c, hv.2.2.2.2.2.2.1] at h2; rw [c] at h1; exact hv.2.2.2.2.1 (h2.trans h1.symm)
        have hp := hR.old_half_pres _ hop_lt fun l' hl' hlf' heq => hop_nt ((hrew_iff _ hop_lt).mp ⟨l', hl', hlf', heq⟩)
        have hlt0 : S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0 < S.nodeNext := by
          rcases hact.1.2 with c | c
          · rw [c, hv.2.2.2.2.2.1]; exact hv.2.2.1
          · rw [c, hv.2.2.2.2.2.2.1]; exact hv.1
        dsimp only; rw [hop, hp.1]; exact ⟨rfl, hlt0⟩
      rcases (hiffX h₁).mp hh₁ with ⟨te₁, hte₁, hi₁, hd₁⟩ | ⟨l₁, hl₁, hlf₁, _, rfl⟩ <;>
      rcases (hiffX h₂).mp hh₂ with ⟨te₂, hte₂, hi₂, hd₂⟩ | ⟨l₂, hl₂, hlf₂, _, rfl⟩
      · obtain ⟨y₁, _, hay₁, hly₁, hy₁_eq, hdir₁⟩ := hopp_int te₁ hte₁ hi₁ h₁ hd₁
        obtain ⟨y₂, _, hay₂, hly₂, hy₂_eq, hdir₂⟩ := hopp_int te₂ hte₂ hi₂ h₂ hd₂
        have hy_eq : y₁ = y₂ := countIntNodes_inj hay₁ hly₁ hay₂ hly₂ (by wr_omega)
        subst hy_eq
        -- Both `te₁` and `te₂` connect `x` to `y₁` in `St`, so their half-edges at `x` agree by `hdllSt.2.2.2`!
        have hv1 := hVt.te_valid te₁ ⟨hi₁.1, hi₁.2.1, hi₁.2.2.1⟩
        have mkH : ∀ te (hi : isIntTE St te),
            ((St.hNode.getD (2 * te) 0 = x ∧ y₁ = St.hNode.getD (2 * te + 1) 0) ∨
             (St.hNode.getD (2 * te + 1) 0 = x ∧ y₁ = St.hNode.getD (2 * te) 0)) →
            ∃ hSt ∈ St.nodeHalfEdges x, St.hNode.getD (St.hOpp.getD hSt 0) 0 = y₁ ∧
              St.hEdge.getD hSt 0 = te ∧
              (hSt = 2 * te → St.hNode.getD (2 * te) 0 = x) ∧
              (hSt = 2 * te + 1 → St.hNode.getD (2 * te + 1) 0 = x) := by
          intro te hi hdir
          have hv := hVt.te_valid te ⟨hi.1, hi.2.1, hi.2.2.1⟩
          rcases hdir with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
          · refine ⟨2 * te, (hdllSt.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hi.1, hi.2.1, hi.2.2.1⟩,
              Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩, by rw [hv.2.2.2.2.2.1, ← hy1],
              hv.2.2.2.2.2.2.2.1, fun _ => hx0, fun h => by wr_omega⟩
          · refine ⟨2 * te + 1, (hdllSt.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hi.1, hi.2.1, hi.2.2.1⟩,
              Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩, by rw [hv.2.2.2.2.2.2.1, ← hy0],
              hv.2.2.2.2.2.2.2.2, fun h => by wr_omega, fun _ => hx1⟩
        obtain ⟨hs1, hhs1, hop1, hed1, _, _⟩ := mkH te₁ hi₁ hdir₁
        obtain ⟨hs2, hhs2, hop2, hed2, _, _⟩ := mkH te₂ hi₂ hdir₂
        have hs_eq : hs1 = hs2 := hdllSt.2.2.2 hs1 hhs1 hs2 hhs2 (hop1.trans hop2.symm)
        have hte_eq : te₁ = te₂ := by rw [← hed1, hs_eq, hed2]
        subst hte_eq
        rcases hd₁ with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases hd₂ with ⟨a2, rfl⟩ | ⟨a2, rfl⟩
        · rfl
        · exact (hv1.2.2.2.2.1 (a1.trans a2.symm)).elim
        · exact (hv1.2.2.2.2.1 (a2.trans a1.symm)).elim
        · rfl
      · obtain ⟨_, _, _, _, hy₁_eq, _⟩ := hopp_int te₁ hte₁ hi₁ h₁ hd₁
        have hr2 := hopp_rew l₂ hl₂ hlf₂; wr_omega
      · obtain ⟨_, _, _, _, hy₂_eq, _⟩ := hopp_int te₂ hte₂ hi₂ h₂ hd₂
        have hr1 := hopp_rew l₁ hl₁ hlf₁; wr_omega
      · have hr1 := hopp_rew l₁ hl₁ hlf₁
        have hr2 := hopp_rew l₂ hl₂ hlf₂
        exact hdll_t.2.2.2 _ (hleaf_to_hU l₁ hl₁ hlf₁).2.1 _ (hleaf_to_hU l₂ hl₂ hlf₂).2.1
          (hr1.1.symm.trans (heq_opp.trans hr2.1))


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, each leaf of
`St` gives a neighbour of `t` in the tree of `S`. -/
theorem replacedValid_phi_fwd {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
    ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 := by
  intro tNode
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hleaf_to_hU : ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU :=
    replacedValid_leaf_to_half hVA ht_cap ht_act ht_deg hVAt hR
  intro ℓ
  have hlt := hVt.active_lt ℓ.1.1 ℓ.1.2.1 ℓ.1.2.2
  have hlf : isLeafNode St ℓ.1.1 := ⟨hlt, ℓ.1.2.2, (hVt.leaf_flag ℓ.1).1.mpr ℓ.2⟩
  have hu := hleaf_to_hU ℓ.1.1 hlt hlf
  have hact := (hdll_t.2.2.1 _).mp hu.2.1
  have hv := hV.te_valid _ hact.1.1
  rcases hact.1.2 with c | c
  · have ht0 : S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 = t :=
      (congrArg (fun k => S.hNode.getD k 0) c).symm.trans hact.2
    refine ⟨⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0 + 1) 0,
      lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩,
      ⟨fun heq => hv.2.2.2.2.1 (ht0.trans (congrArg Subtype.val heq)), _, hact.1.1, Or.inl ⟨ht0, rfl⟩⟩,
      by dsimp only; rw [congrArg (fun k => S.hOpp.getD k 0) c, hv.2.2.2.2.2.1]⟩
  · have ht1 : S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0 + 1) 0 = t :=
      (congrArg (fun k => S.hNode.getD k 0) c).symm.trans hact.2
    refine ⟨⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0,
      lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩,
      ⟨fun heq => hv.2.2.2.2.1 ((congrArg Subtype.val heq).symm.trans ht1.symm), _, hact.1.1, Or.inr ⟨rfl, ht1⟩⟩,
      by dsimp only; rw [congrArg (fun k => S.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the map from the
leaves of `St` to the neighbours of `t` is a bijection. -/
theorem replacedValid_phi_bij {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
    let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} → {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
      fun ℓ => ⟨((replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR) ℓ).choose, ((replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR) ℓ).choose_spec.1⟩
    Function.Bijective φ_to := by
  intro tNode φ_to
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  have hphi_fwd : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 :=
    replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  have hphi_val : ∀ ℓ, (φ_to ℓ).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 :=
    fun ℓ => (hphi_fwd ℓ).choose_spec.2
  constructor
  · intro ℓ₁ ℓ₂ heq
    have hval : (φ_to ℓ₁).1.1 = (φ_to ℓ₂).1.1 := congrArg (fun z => z.1.1) heq
    rw [hphi_val ℓ₁, hphi_val ℓ₂] at hval
    have hl1 : isLeafNode St ℓ₁.1.1 := ⟨hVt.active_lt _ ℓ₁.1.2.1 ℓ₁.1.2.2, ℓ₁.1.2.2, (hVt.leaf_flag ℓ₁.1).1.mpr ℓ₁.2⟩
    have hl2 : isLeafNode St ℓ₂.1.1 := ⟨hVt.active_lt _ ℓ₂.1.2.1 ℓ₂.1.2.2, ℓ₂.1.2.2, (hVt.leaf_flag ℓ₂.1).1.mpr ℓ₂.2⟩
    have hu1 := hleaf_to_hU _ hl1.1 hl1
    have hu2 := hleaf_to_hU _ hl2.1 hl2
    have hh_eq := hdll_t.2.2.2 _ hu1.2.1 _ hu2.2.1 hval
    have he_eq : St.nLeafEdge.getD ℓ₁.1.1 0 = St.nLeafEdge.getD ℓ₂.1.1 0 := by rw [← hu1.2.2, hh_eq, hu2.2.2]
    exact Subtype.ext (hVt.leaf_inj ℓ₁.1 ℓ₂.1 ℓ₁.2 ℓ₂.2 he_eq)
  · intro ⟨u, hu_adj⟩
    obtain ⟨_, te, hte, hor⟩ := hu_adj
    have hv := hV.te_valid te hte
    have ⟨hU, hhU, hopU⟩ : ∃ hU ∈ S.nodeHalfEdges t, S.hNode.getD (S.hOpp.getD hU 0) 0 = u.1 := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨2 * te, (hdll_t.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ hte,
          Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, h1⟩, by rw [hv.2.2.2.2.2.1, h2]⟩
      · exact ⟨2 * te + 1, (hdll_t.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ hte,
          Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, h2⟩, by rw [hv.2.2.2.2.2.2.1, h1]⟩
    obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf hU hhU
    have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
    refine ⟨⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩, Subtype.ext (Subtype.ext ?_)⟩
    rw [hphi_val, heq, hopU]


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the tree of `S'`
is the tree of `S` with the node `t` replaced by the tree of `St`. -/
theorem replacedValid_isReplacedGraph {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
    let inl : {u : S.ActiveNode // u ≠ tNode} → S'.ActiveNode := fun u =>
      have hlt : u.1.1 < S.nodeNext := (hVA.valid).active_lt u.1.1 u.1.2.1 u.1.2.2
      have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
      ⟨u.1.1, hR.caps.1.symm ▸ u.1.2.1, (hR.node_old u.1.1 hlt hne).1.trans u.1.2.2⟩
    let inr : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x} → S'.ActiveNode := fun x =>
      have hlt : x.1.1 < St.nodeNext := (hVAt.valid).active_lt x.1.1 x.1.2.1 x.1.2.2
      have hl0 : St.nIsLeaf.getD x.1.1 0 = 0 := by
        have h01 := ((hVAt.valid).leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
          have := ((hVAt.valid).leaf_flag x.1).1.mp h; wr_omega
        rcases h01 with h | h <;> wr_omega
      have hnm := hR.node_new x.1.1 hlt x.1.2.2 hl0
      have hclt := countIntNodes_lt_of_int St hlt ⟨x.1.2.2, hl0⟩
      ⟨nodeMap.getD x.1.1 0,
       lt_of_lt_of_le (by rw [hnm.1, hR.nodeNext_eq]; wr_omega) hR.structV.nodeNext_le,
       by rw [hnm.1]; exact hnm.2.1⟩
    let φ_to : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} → {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
      fun ℓ => ⟨((replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR) ℓ).choose, ((replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR) ℓ).choose_spec.1⟩
    let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃ {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
      Equiv.ofBijective φ_to (replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR)
    IsReplacedGraph S.activeTree St.activeTree S'.activeTree tNode inl inr φ := by
  intro tNode inl inr φ_to φ
  have hV := hVA.valid
  have hVt := hVAt.valid
  have ht3 : 3 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩ :=
    (hV.supercubic ⟨t, ht_cap, ht_act⟩).resolve_left (by wr_omega)
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hact_class : ∀ y : S'.ActiveNode,
      (y.1 < S.nodeNext ∧ y.1 ≠ t ∧ S.nActive.getD y.1 0 = 1) ∨
      (∃ x < St.nodeNext, St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 ∧
        y.1 = nodeMap.getD x 0 ∧ y.1 = S.nodeNext + countIntNodes St x) :=
    replacedValid_act_class hVA ht_cap ht_act ht_deg hVAt hR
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
  have hphi_fwd : ∀ ℓ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1},
      let hU := S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0
      ∃ u : S.ActiveNode, S.activeTree.Adj tNode u ∧ u.1 = S.hNode.getD (S.hOpp.getD hU 0) 0 :=
    replacedValid_phi_fwd hVA ht_cap ht_act ht_deg hVAt hR
  have hphi_val : ∀ ℓ, (φ_to ℓ).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 :=
    fun ℓ => (hphi_fwd ℓ).choose_spec.2
  have hphi_bij : Function.Bijective φ_to :=
    replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR
  refine ⟨ht3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `leaf_nbr_int`
    intro ℓ hℓ
    have hlt := hVt.active_lt ℓ.1 ℓ.2.1 ℓ.2.2
    have hlf : isLeafNode St ℓ.1 := ⟨hlt, ℓ.2.2, (hVt.leaf_flag ℓ).1.mpr hℓ⟩
    have hlopp := leaf_opp_internal hVt hintEx hlf
    wr_set hL := St.nEdgeHead.getD ℓ.1 0
    wr_set hV := St.hOpp.getD hL 0
    wr_set v := St.hNode.getD hV 0
    have hv_cap : v < St.capN := lt_of_lt_of_le hlopp.2.2.2.2.2.2.2.2.1 hVt.nodeNext_le
    have hv_deg : 2 ≤ St.activeTree.degree ⟨v, hv_cap, hlopp.2.2.2.2.2.2.2.2.2.1⟩ :=
      hVt.deg_ge2_of_isLeaf_zero _ hlopp.2.2.2.2.2.2.2.2.2.2.1
    have hte := hlopp.2.2.2.2.2.2.2.1
    have hv_te := hVt.te_valid _ hte
    have hdllL := hVt.node_dll ℓ.1 ℓ.2.1 ℓ.2.2
    have hhL_mem : hL ∈ St.nodeHalfEdges ℓ.1 := by
      have h1 := hdllL.1.head_eq
      cases hs : St.nodeHalfEdges ℓ.1 with
      | nil => rw [hs] at h1; simp only [List.headD_nil] at h1; have := hlopp.1; wr_omega
      | cons a as => rw [hs] at h1; simp only [List.headD_cons] at h1; dsimp only [hL]; rw [h1]; exact List.mem_cons_self ..
    have hactL := (hdllL.2.2.1 hL).mp hhL_mem
    refine ⟨⟨v, hv_cap, hlopp.2.2.2.2.2.2.2.2.2.1⟩, ⟨?_, _, hte, ?_⟩, hv_deg⟩
    · intro heq; have hlv : ℓ.1 = v := congrArg Subtype.val heq
      have h1 := hlopp.2.2.2.2.2.2.2.2.2.2.1; dsimp only [v, hV] at hlv; rw [← hlv] at h1; have := hlf.2.2; wr_omega
    · rcases hactL.1.2 with c | c
      · left
        exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hlopp.2.2.2.2.1,
          by dsimp only [v, hV]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv_te.2.2.2.2.2.1]⟩
      · right
        exact ⟨by dsimp only [v, hV]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv_te.2.2.2.2.2.2.1],
          (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hlopp.2.2.2.2.1⟩
  · -- `inl_inj`
    intro u₁ u₂ heq; exact Subtype.ext (Subtype.ext (congrArg (fun z : S'.ActiveNode => z.1) heq))
  · -- `inr_inj`
    intro x₁ x₂ heq
    have hval : nodeMap.getD x₁.1.1 0 = nodeMap.getD x₂.1.1 0 := congrArg Subtype.val heq
    have hlt1 := hVt.active_lt _ x₁.1.2.1 x₁.1.2.2
    have hlt2 := hVt.active_lt _ x₂.1.2.1 x₂.1.2.2
    have hl1 : St.nIsLeaf.getD x₁.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x₁.1).2; have hne1 : St.nIsLeaf.getD x₁.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x₁.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hl2 : St.nIsLeaf.getD x₂.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x₂.1).2; have hne1 : St.nIsLeaf.getD x₂.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x₂.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    rw [(hR.node_new _ hlt1 x₁.1.2.2 hl1).1, (hR.node_new _ hlt2 x₂.1.2.2 hl2).1] at hval
    exact Subtype.ext (Subtype.ext (countIntNodes_inj x₁.1.2.2 hl1 x₂.1.2.2 hl2 (by wr_omega)))
  · -- `disj`
    intro u x heq
    have hval : u.1.1 = nodeMap.getD x.1.1 0 := congrArg Subtype.val heq
    have hltU := hV.active_lt _ u.1.2.1 u.1.2.2
    have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
    have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    rw [(hR.node_new _ hltX x.1.2.2 hlX).1] at hval; wr_omega
  · -- `cover`
    intro z
    rcases hact_class z with ⟨hlt, hne, haS⟩ | ⟨x, hx, haX, hlX, hz_eq, _⟩
    · left; exact ⟨⟨⟨z.1, hR.caps.1 ▸ z.2.1, haS⟩, fun h => hne (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
    · right
      have hx_cap : x < St.capN := lt_of_lt_of_le hx hVt.nodeNext_le
      exact ⟨⟨⟨x, hx_cap, haX⟩, hVt.deg_ge2_of_isLeaf_zero _ hlX⟩, Subtype.ext hz_eq.symm⟩
  · -- `adj_ext`
    intro u₁ u₂
    have hlt1 := hV.active_lt _ u₁.1.2.1 u₁.1.2.2
    have hlt2 := hV.active_lt _ u₂.1.2.1 u₂.1.2.2
    have hne1 : u₁.1.1 ≠ t := fun h => u₁.2 (Subtype.ext h)
    have hne2 : u₂.1.1 ≠ t := fun h => u₂.2 (Subtype.ext h)
    constructor
    · rintro ⟨hne, te, hte, hor⟩
      rcases hte_class te hte with ⟨hlt_te, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
      · have hv := hV.te_valid te hactS
        have hnot_t : 2 * te ∉ S.nodeHalfEdges t ∧ 2 * te + 1 ∉ S.nodeHalfEdges t := by
          constructor <;> intro hm
          · obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf _ hm
            have hrw := hR.rewired_leaf l hl hlf
            have hlopp := leaf_opp_internal hVt hintEx hlf
            have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
            have hge : S.nodeNext ≤ S'.hNode.getD (2 * te) 0 := by rw [← heq, hrw.2.2.2.2, hnm.1]; wr_omega
            rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [inl] at h1 <;> wr_omega
          · obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf _ hm
            have hrw := hR.rewired_leaf l hl hlf
            have hlopp := leaf_opp_internal hVt hintEx hlf
            have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
            have hge : S.nodeNext ≤ S'.hNode.getD (2 * te + 1) 0 := by rw [← heq, hrw.2.2.2.2, hnm.1]; wr_omega
            rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> dsimp only [inl] at h2 <;> wr_omega
        have hp0 := (hR.old_half_pres (2 * te) (by wr_omega) fun l hl hlf heq => hnot_t.1 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
        have hp1 := (hR.old_half_pres (2 * te + 1) (by wr_omega) fun l hl hlf heq => hnot_t.2 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
        refine ⟨fun h => hne (congrArg inl (Subtype.ext h)), te, hactS, ?_⟩
        rw [hp0, hp1] at hor; exact hor
      · have htn := hR.te_new te_t hte_t hint
        have hv := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
        have hnm0 := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
        rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [inl] at h1 <;> rw [htn.2.1, hnm0.1] at h1 <;> wr_omega
    · rintro ⟨hne, te, hactS, hor⟩
      have hv := hV.te_valid te hactS
      have hnot_t : 2 * te ∉ S.nodeHalfEdges t ∧ 2 * te + 1 ∉ S.nodeHalfEdges t := by
        constructor <;> intro hm
        · have hnd := ((hdll_t.2.2.1 _).mp hm).2
          rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne1 (h1.symm.trans hnd)
          · exact hne2 (h1.symm.trans hnd)
        · have hnd := ((hdll_t.2.2.1 _).mp hm).2
          rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne2 (h2.symm.trans hnd)
          · exact hne1 (h2.symm.trans hnd)
      have hp0 := (hR.old_half_pres (2 * te) (by have := hactS.2.1; wr_omega) fun l hl hlf heq =>
        hnot_t.1 ((hrew_iff _ (by have := hactS.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
      have hp1 := (hR.old_half_pres (2 * te + 1) (by have := hactS.2.1; wr_omega) fun l hl hlf heq =>
        hnot_t.2 ((hrew_iff _ (by have := hactS.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
      refine ⟨fun h => hne (Subtype.ext (congrArg (fun z : S'.ActiveNode => z.1) h)), te,
        ⟨hactS.1, by rw [hR.teNext_eq]; have := hactS.2.1; wr_omega, (hR.te_old te hactS.2.1).1.trans hactS.2.2⟩, ?_⟩
      dsimp only [inl]; rw [hp0, hp1]; exact hor
  · -- `adj_int`
    intro x₁ x₂
    have hlt1 := hVt.active_lt _ x₁.1.2.1 x₁.1.2.2
    have hlt2 := hVt.active_lt _ x₂.1.2.1 x₂.1.2.2
    have hl1 : St.nIsLeaf.getD x₁.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x₁.1).2; have hne1 : St.nIsLeaf.getD x₁.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x₁.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hl2 : St.nIsLeaf.getD x₂.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x₂.1).2; have hne1 : St.nIsLeaf.getD x₂.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x₂.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnm1 := hR.node_new _ hlt1 x₁.1.2.2 hl1
    have hnm2 := hR.node_new _ hlt2 x₂.1.2.2 hl2
    constructor
    · rintro ⟨hne, te, hte, hor⟩
      rcases hte_class te hte with ⟨hlt_te, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
      · -- Impossible: an old edge `te < S.teNext` has at least one endpoint NOT in `nodeHalfEdges t`, hence `< S.nodeNext`!
        exfalso
        have hv := hV.te_valid te hactS
        have hnot_both : 2 * te ∉ S.nodeHalfEdges t ∨ 2 * te + 1 ∉ S.nodeHalfEdges t := by
          by_contra hboth; push Not at hboth
          exact hv.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hboth.1).2.trans ((hdll_t.2.2.1 _).mp hboth.2).2.symm)
        rcases hnot_both with hnt | hnt
        · have hp := (hR.old_half_pres (2 * te) (by wr_omega) fun l hl hlf heq => hnt ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          have := hv.1
          rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [inr] at h1
          · rw [hp, hnm1.1] at h1; wr_omega
          · rw [hp, hnm2.1] at h1; wr_omega
        · have hp := (hR.old_half_pres (2 * te + 1) (by wr_omega) fun l hl hlf heq => hnt ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          have := hv.2.2.1
          rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> dsimp only [inr] at h2
          · rw [hp, hnm2.1] at h2; wr_omega
          · rw [hp, hnm1.1] at h2; wr_omega
      · have htn := hR.te_new te_t hte_t hint
        have hv := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
        have hnmA := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
        have hnmB := hR.node_new _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
        refine ⟨fun h => hne (congrArg inr (Subtype.ext h)), te_t, ⟨hint.1, hint.2.1, hint.2.2.1⟩, ?_⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [inr] at h1 h2
        · left; rw [htn.2.1, hnmA.1, hnm1.1] at h1; rw [htn.2.2.1, hnmB.1, hnm2.1] at h2
          exact ⟨countIntNodes_inj hv.2.1 hint.2.2.2.1 x₁.1.2.2 hl1 (by wr_omega),
                 countIntNodes_inj hv.2.2.2.1 hint.2.2.2.2 x₂.1.2.2 hl2 (by wr_omega)⟩
        · right; rw [htn.2.1, hnmA.1, hnm2.1] at h1; rw [htn.2.2.1, hnmB.1, hnm1.1] at h2
          exact ⟨countIntNodes_inj hv.2.1 hint.2.2.2.1 x₂.1.2.2 hl2 (by wr_omega),
                 countIntNodes_inj hv.2.2.2.1 hint.2.2.2.2 x₁.1.2.2 hl1 (by wr_omega)⟩
    · rintro ⟨hne, te_t, hte_t, hor⟩
      have hint : isIntTE St te_t := ⟨hte_t.1, hte_t.2.1, hte_t.2.2, by
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm ▸ hl1, h2.symm ▸ hl2⟩
        · exact ⟨h1.symm ▸ hl2, h2.symm ▸ hl1⟩⟩
      have htn := hR.te_new te_t hte_t.2.1 hint
      refine ⟨fun h => hne (Subtype.ext (by
        have hval : nodeMap.getD x₁.1.1 0 = nodeMap.getD x₂.1.1 0 := congrArg Subtype.val h
        rw [hnm1.1, hnm2.1] at hval
        exact countIntNodes_inj x₁.1.2.2 hl1 x₂.1.2.2 hl2 (by wr_omega))),
        S.teNext + countIntEdges St te_t,
        ⟨by have := hV.teNext_pos; wr_omega, by rw [hR.teNext_eq]; have := countIntEdges_lt St hte_t.2.1 hint; wr_omega, htn.1⟩, ?_⟩
      dsimp only [inr]; rw [htn.2.1, htn.2.2.1]
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2]; exact ⟨rfl, rfl⟩
  · -- `adj_cross`
    intro u x
    have hltU := hV.active_lt _ u.1.2.1 u.1.2.2
    have hneU : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
    have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnmX := hR.node_new _ hltX x.1.2.2 hlX
    constructor
    · rintro ⟨_, te, hte, hor⟩
      rcases hte_class te hte with ⟨hlt_te, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
      · have hv := hV.te_valid te hactS
        -- The `inr x` endpoint must have been rewired (since `≥ S.nodeNext`), so it was in `S.nodeHalfEdges t`!
        have hcase : (2 * te ∈ S.nodeHalfEdges t ∧ S'.hNode.getD (2 * te) 0 = nodeMap.getD x.1.1 0 ∧
            S.hNode.getD (2 * te + 1) 0 = u.1.1) ∨
          (2 * te + 1 ∈ S.nodeHalfEdges t ∧ S'.hNode.getD (2 * te + 1) 0 = nodeMap.getD x.1.1 0 ∧
            S.hNode.getD (2 * te) 0 = u.1.1) := by
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [inl, inr] at h1 h2
          · right
            have hm1 : 2 * te + 1 ∈ S.nodeHalfEdges t := by
              by_contra hnt
              have hp := (hR.old_half_pres (2 * te + 1) (by wr_omega) fun l hl hlf heq => hnt ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
              have := hv.2.2.1; rw [hp, hnmX.1] at h2; wr_omega
            have hnt0 : 2 * te ∉ S.nodeHalfEdges t := fun hm0 =>
              hv.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm0).2.trans ((hdll_t.2.2.1 _).mp hm1).2.symm)
            have hp0 := (hR.old_half_pres (2 * te) (by wr_omega) fun l hl hlf heq => hnt0 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
            exact ⟨hm1, h2, hp0.symm.trans h1⟩
          · left
            have hm0 : 2 * te ∈ S.nodeHalfEdges t := by
              by_contra hnt
              have hp := (hR.old_half_pres (2 * te) (by wr_omega) fun l hl hlf heq => hnt ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
              have := hv.1; rw [hp, hnmX.1] at h1; wr_omega
            have hnt1 : 2 * te + 1 ∉ S.nodeHalfEdges t := fun hm1 =>
              hv.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm0).2.trans ((hdll_t.2.2.1 _).mp hm1).2.symm)
            have hp1 := (hR.old_half_pres (2 * te + 1) (by wr_omega) fun l hl hlf heq => hnt1 ((hrew_iff _ (by wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
            exact ⟨hm0, h1, hp1.symm.trans h2⟩
        -- From the rewired half-edge `hU ∈ S.nodeHalfEdges t`, recover the leaf `l` with `φ l = u` and `l ~ x` in `St`!
        have ⟨hU, hhU, hnodeU, hoppU, hu_adj⟩ :
            ∃ hU ∈ S.nodeHalfEdges t, S'.hNode.getD hU 0 = nodeMap.getD x.1.1 0 ∧
              S.hNode.getD (S.hOpp.getD hU 0) 0 = u.1.1 ∧ S.activeTree.Adj tNode u.1 := by
          rcases hcase with ⟨hm0, h1, h2⟩ | ⟨hm1, h1, h2⟩
          · exact ⟨2 * te, hm0, h1, by rw [hv.2.2.2.2.2.1, h2],
              ⟨u.2.symm, te, hactS, Or.inl ⟨((hdll_t.2.2.1 _).mp hm0).2, h2⟩⟩⟩
          · exact ⟨2 * te + 1, hm1, h1, by rw [hv.2.2.2.2.2.2.1, h2],
              ⟨u.2.symm, te, hactS, Or.inr ⟨h2, ((hdll_t.2.2.1 _).mp hm1).2⟩⟩⟩
        obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf hU hhU
        have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
        have hld := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
        have hphi_eq : φ ⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩ = ⟨u.1, hu_adj⟩ :=
          Subtype.ext (Subtype.ext (by change (φ_to _).1.1 = u.1.1; rw [hphi_val, heq, hoppU]))
        have hsymm : φ.symm ⟨u.1, hu_adj⟩ = ⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩ :=
          (Equiv.symm_apply_eq φ).mpr hphi_eq.symm
        have hrw := hR.rewired_leaf l hl hlf
        have hlopp := leaf_opp_internal hVt hintEx hlf
        have hnmV := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
        have hxv : St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0 = x.1.1 := by
          have h1 : nodeMap.getD (St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0) 0 = nodeMap.getD x.1.1 0 := by
            rw [← hrw.2.2.2.2, heq, hnodeU]
          rw [hnmV.1, hnmX.1] at h1
          exact countIntNodes_inj hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 x.1.2.2 hlX (by wr_omega)
        refine ⟨hu_adj, ?_⟩
        rw [hsymm]
        -- `l` is adjacent to `x` in `St` via `St.hEdge[St.nEdgeHead[l]]`!
        have hteL := hlopp.2.2.2.2.2.2.2.1
        have hvL := hVt.te_valid _ hteL
        have hdllL := hVt.node_dll l hl_cap hlf.2.1
        have hhL_mem : St.nEdgeHead.getD l 0 ∈ St.nodeHalfEdges l := by
          have h1 := hdllL.1.head_eq
          cases hs : St.nodeHalfEdges l with
          | nil => rw [hs] at h1; simp only [List.headD_nil] at h1; have := hlopp.1; wr_omega
          | cons a as => rw [hs] at h1; simp only [List.headD_cons] at h1; rw [h1]; exact List.mem_cons_self ..
        have hactL := (hdllL.2.2.1 _).mp hhL_mem
        refine ⟨fun h => by have := congrArg Subtype.val h; dsimp only at this; rw [← this] at hlX; have := hlf.2.2; wr_omega,
          _, hteL, ?_⟩
        rcases hactL.1.2 with c | c
        · left; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hlopp.2.2.2.2.1,
            by rw [← hvL.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hxv]⟩
        · right; exact ⟨by rw [← hvL.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hxv],
            (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hlopp.2.2.2.2.1⟩
      · exfalso
        have htn := hR.te_new te_t hte_t hint
        have hv := hVt.te_valid te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
        have hnm0 := hR.node_new _ hv.1 hv.2.1 hint.2.2.2.1
        have hnm1 := hR.node_new _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
        rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> dsimp only [inl] at *
        · rw [htn.2.1, hnm0.1] at h1; wr_omega
        · rw [htn.2.2.1, hnm1.1] at h2; wr_omega
    · -- Reverse direction of `adj_cross`
      rintro ⟨hu_adj, hℓx⟩
      wr_set ℓ := φ.symm ⟨u.1, hu_adj⟩
      have hltL := hVt.active_lt _ ℓ.1.2.1 ℓ.1.2.2
      have hlf : isLeafNode St ℓ.1.1 := ⟨hltL, ℓ.1.2.2, (hVt.leaf_flag ℓ.1).1.mpr ℓ.2⟩
      have hlopp := leaf_opp_internal hVt hintEx hlf
      -- Since `ℓ` has degree 1 and `ℓ ~ x` in `St`, the unique neighbor of `ℓ` in `St` is `x`!
      have hxv : St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD ℓ.1.1 0) 0) 0 = x.1.1 := by
        have hv_cap : St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD ℓ.1.1 0) 0) 0 < St.capN :=
          lt_of_lt_of_le hlopp.2.2.2.2.2.2.2.2.1 hVt.nodeNext_le
        have hteL := hlopp.2.2.2.2.2.2.2.1
        have hvL := hVt.te_valid _ hteL
        have hdllL := hVt.node_dll ℓ.1.1 ℓ.1.2.1 ℓ.1.2.2
        have hhL_mem : St.nEdgeHead.getD ℓ.1.1 0 ∈ St.nodeHalfEdges ℓ.1.1 := by
          have h1 := hdllL.1.head_eq
          cases hs : St.nodeHalfEdges ℓ.1.1 with
          | nil => rw [hs] at h1; simp only [List.headD_nil] at h1; have := hlopp.1; wr_omega
          | cons a as => rw [hs] at h1; simp only [List.headD_cons] at h1; rw [h1]; exact List.mem_cons_self ..
        have hactL := (hdllL.2.2.1 _).mp hhL_mem
        have hadj_v : St.activeTree.Adj ℓ.1 ⟨_, hv_cap, hlopp.2.2.2.2.2.2.2.2.2.1⟩ := by
          refine ⟨fun h => by have h0 := congrArg Subtype.val h; dsimp only at h0; have h1 := hlf.2.2; rw [h0] at h1; have := hlopp.2.2.2.2.2.2.2.2.2.2.1; wr_omega,
            _, hteL, ?_⟩
          rcases hactL.1.2 with c | c
          · left; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hlopp.2.2.2.2.1,
              by rw [← hvL.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c]⟩
          · right; exact ⟨by rw [← hvL.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c],
              (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hlopp.2.2.2.2.1⟩
        by_contra hne
        have h2 : 2 ≤ (St.activeTree.neighborFinset ℓ.1).card :=
          Finset.one_lt_card.mpr ⟨_, (SimpleGraph.mem_neighborFinset ..).mpr hadj_v,
            x.1, (SimpleGraph.mem_neighborFinset ..).mpr hℓx, fun h => hne (congrArg Subtype.val h)⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; have := ℓ.2; wr_omega
      -- Now take `hU = S.eToH[St.nLeafEdge[ℓ]] ∈ S.nodeHalfEdges t`; its edge `te = S.hEdge[hU]` connects `inl u` and `inr x` in `S'`!
      have hu := hleaf_to_hU _ hltL hlf
      have hactU := (hdll_t.2.2.1 _).mp hu.2.1
      wr_set te := S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0
      have hvU := hV.te_valid te hactU.1.1
      have hrw := hR.rewired_leaf _ hltL hlf
      have hopp_u : S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 = u.1.1 := by
        have h1 : (φ ℓ).1.1 = u.1.1 := by simp [ℓ]
        exact (hphi_val ℓ).symm.trans h1
      have hne_ux : inl u ≠ inr x := fun h => by
        have hval : u.1.1 = nodeMap.getD x.1.1 0 := congrArg Subtype.val h
        rw [hnmX.1] at hval; wr_omega
      refine ⟨hne_ux, te,
        ⟨hactU.1.1.1, by rw [hR.teNext_eq]; have := hactU.1.1.2.1; wr_omega, (hR.te_old te hactU.1.1.2.1).1.trans hactU.1.1.2.2⟩, ?_⟩
      rcases hactU.1.2 with c | c
      · right
        have hnt1 : 2 * te + 1 ∉ S.nodeHalfEdges t := fun hm1 =>
          hvU.2.2.2.2.1 (((congrArg (fun k => S.hNode.getD k 0) c).symm.trans ((hdll_t.2.2.1 _).mp hu.2.1).2).trans
            ((hdll_t.2.2.1 _).mp hm1).2.symm)
        have hp1 := (hR.old_half_pres (2 * te + 1) (by have := hactU.1.1.2.1; wr_omega) fun l' hl' hlf' heq =>
          hnt1 ((hrew_iff _ (by have := hactU.1.1.2.1; wr_omega)).mp ⟨l', hl', hlf', heq⟩)).1
        dsimp only [inl, inr]
        exact ⟨by rw [← c, hrw.2.2.2.2, hxv],
               by rw [hp1, ← hvU.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hopp_u]⟩
      · left
        have hnt0 : 2 * te ∉ S.nodeHalfEdges t := fun hm0 =>
          hvU.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm0).2.trans
            (((congrArg (fun k => S.hNode.getD k 0) c).symm.trans ((hdll_t.2.2.1 _).mp hu.2.1).2)).symm)
        have hp0 := (hR.old_half_pres (2 * te) (by have := hactU.1.1.2.1; wr_omega) fun l' hl' hlf' heq =>
          hnt0 ((hrew_iff _ (by have := hactU.1.1.2.1; wr_omega)).mp ⟨l', hl', hlf', heq⟩)).1
        dsimp only [inl, inr]
        exact ⟨by rw [hp0, ← hvU.2.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hopp_u],
               by rw [← c, hrw.2.2.2.2, hxv]⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, an old node
keeps its degree. -/
theorem replacedValid_degree_inl {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
    let inl : {u : S.ActiveNode // u ≠ tNode} → S'.ActiveNode := fun u =>
      have hlt : u.1.1 < S.nodeNext := (hVA.valid).active_lt u.1.1 u.1.2.1 u.1.2.2
      have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
      ⟨u.1.1, hR.caps.1.symm ▸ u.1.2.1, (hR.node_old u.1.1 hlt hne).1.trans u.1.2.2⟩
    ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 := by
  intro tNode inl
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hnode_dll' : ∀ y < S'.capN, S'.nActive.getD y 0 = 1 →
      ValidDLL (S'.nEdgeHead.getD y 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges y) ∧
      (S'.nodeHalfEdges y).length = S'.nDeg.getD y 0 ∧
      (∀ h, h ∈ S'.nodeHalfEdges y ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = y) ∧
      (∀ h₁ ∈ S'.nodeHalfEdges y, ∀ h₂ ∈ S'.nodeHalfEdges y,
        S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂) :=
    replacedValid_node_dll hVA ht_cap ht_act ht_deg hVAt hR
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
  intro u
  have hlt := hV.active_lt _ u.1.2.1 u.1.2.2
  have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
  have hdllY := hnode_dll' (inl u).1 (inl u).2.1 (inl u).2.2
  have hdllS := hV.node_dll u.1.1 u.1.2.1 u.1.2.2
  let f : S.ActiveNode → S'.ActiveNode := fun w =>
    if hw : w = tNode then
      if hadj : S.activeTree.Adj tNode u.1 then
        let ℓ := φ.symm ⟨u.1, hadj⟩
        inr ⟨(hRepG.leaf_nbr_int ℓ.1 ℓ.2).choose, (hRepG.leaf_nbr_int ℓ.1 ℓ.2).choose_spec.2⟩
      else inl u
    else inl ⟨w, hw⟩
  have hbij : (S.activeTree.neighborFinset u.1).image f = S'.activeTree.neighborFinset (inl u) := by
    ext z; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, huw, rfl⟩
      dsimp only [f]
      by_cases hwt : w = tNode
      · subst hwt
        rw [dite_eq_left rfl, dite_eq_left huw.symm]
        wr_set ℓ := φ.symm ⟨u.1, huw.symm⟩
        exact (hRepG.adj_cross u _).mpr ⟨huw.symm, (hRepG.leaf_nbr_int ℓ.1 ℓ.2).choose_spec.1⟩
      · rw [dite_eq_right hwt]; exact (hRepG.adj_ext u ⟨w, hwt⟩).mpr huw
    · intro huz
      rcases hRepG.cover z with ⟨w, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨w.1, (hRepG.adj_ext u w).mp huz, by dsimp only [f]; rw [dite_eq_right w.2]⟩
      · obtain ⟨htu, hℓx⟩ := (hRepG.adj_cross u x).mp huz
        refine ⟨tNode, htu.symm, ?_⟩
        dsimp only [f]; rw [dite_eq_left rfl, dite_eq_left htu]
        congr 1; apply Subtype.ext
        wr_set ℓ := φ.symm ⟨u.1, htu⟩
        have h1 := (hRepG.leaf_nbr_int ℓ.1 ℓ.2).choose_spec.1
        by_contra hne_v
        have h2 : 2 ≤ (St.activeTree.neighborFinset ℓ.1).card :=
          Finset.one_lt_card.mpr ⟨_, (SimpleGraph.mem_neighborFinset ..).mpr h1,
            x.1, (SimpleGraph.mem_neighborFinset ..).mpr hℓx, hne_v⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; have := ℓ.2; wr_omega
  have hinj : Set.InjOn f (S.activeTree.neighborFinset u.1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    dsimp only [f] at heq
    by_cases h1 : w₁ = tNode <;> by_cases h2 : w₂ = tNode
    · exact h1.trans h2.symm
    · rw [dite_eq_left h1, dite_eq_left (h1 ▸ hw₁.symm), dite_eq_right h2] at heq; exact (hRepG.disj _ _ heq.symm).elim
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (h2 ▸ hw₂.symm)] at heq; exact (hRepG.disj _ _ heq).elim
    · rw [dite_eq_right h1, dite_eq_right h2] at heq; exact congrArg Subtype.val (hRepG.inl_inj heq)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← hbij, Finset.card_image_of_injOn hinj]


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, an internal node
of `St` keeps its degree. -/
theorem replacedValid_degree_inr {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    let inr : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x} → S'.ActiveNode := fun x =>
      have hlt : x.1.1 < St.nodeNext := (hVAt.valid).active_lt x.1.1 x.1.2.1 x.1.2.2
      have hl0 : St.nIsLeaf.getD x.1.1 0 = 0 := by
        have h01 := ((hVAt.valid).leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
          have := ((hVAt.valid).leaf_flag x.1).1.mp h; wr_omega
        rcases h01 with h | h <;> wr_omega
      have hnm := hR.node_new x.1.1 hlt x.1.2.2 hl0
      have hclt := countIntNodes_lt_of_int St hlt ⟨x.1.2.2, hl0⟩
      ⟨nodeMap.getD x.1.1 0,
       lt_of_lt_of_le (by rw [hnm.1, hR.nodeNext_eq]; wr_omega) hR.structV.nodeNext_le,
       by rw [hnm.1]; exact hnm.2.1⟩
    ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 := by
  intro inr
  have hV := hVA.valid
  have hVt := hVAt.valid
  let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  let inl : {u : S.ActiveNode // u ≠ tNode} → S'.ActiveNode := fun u =>
    have hlt : u.1.1 < S.nodeNext := hV.active_lt u.1.1 u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    ⟨u.1.1, hR.caps.1.symm ▸ u.1.2.1, (hR.node_old u.1.1 hlt hne).1.trans u.1.2.2⟩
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
  intro x
  let g : St.ActiveNode → S'.ActiveNode := fun y =>
    if hy : 2 ≤ St.activeTree.degree y then inr ⟨y, hy⟩
    else
      let u := φ ⟨y, by wr_omega⟩
      inl ⟨u.1, u.2.ne.symm⟩
  have hbij : (St.activeTree.neighborFinset x.1).image g = S'.activeTree.neighborFinset (inr x) := by
    ext z; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      dsimp only [g]
      by_cases hy2 : 2 ≤ St.activeTree.degree y
      · rw [dite_eq_left hy2]; exact (hRepG.adj_int x ⟨y, hy2⟩).mpr hxy
      · rw [dite_eq_right hy2]
        wr_set u := φ ⟨y, by wr_omega⟩
        exact ((hRepG.adj_cross ⟨u.1, u.2.ne.symm⟩ x).mpr ⟨u.2, by simp [u]; exact hxy.symm⟩).symm
    · intro hxz
      rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨htu, hℓx⟩ := (hRepG.adj_cross u x).mp hxz.symm
        wr_set ℓ := φ.symm ⟨u.1, htu⟩
        refine ⟨ℓ.1, hℓx.symm, ?_⟩
        dsimp only [g]; rw [dite_eq_right (by have := ℓ.2; wr_omega)]
        congr 1; apply Subtype.ext; simp [ℓ]
      · exact ⟨y.1, (hRepG.adj_int x y).mp hxz, by dsimp only [g]; rw [dite_eq_left y.2]⟩
  have hinj : Set.InjOn g (St.activeTree.neighborFinset x.1) := by
    intro y₁ _ y₂ _ heq
    dsimp only [g] at heq
    by_cases h1 : 2 ≤ St.activeTree.degree y₁ <;> by_cases h2 : 2 ≤ St.activeTree.degree y₂
    · rw [dite_eq_left h1, dite_eq_left h2] at heq; exact congrArg Subtype.val (hRepG.inr_inj heq)
    · rw [dite_eq_left h1, dite_eq_right h2] at heq; exact (hRepG.disj _ _ heq.symm).elim
    · rw [dite_eq_right h1, dite_eq_left h2] at heq; exact (hRepG.disj _ _ heq).elim
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      have hu := congrArg Subtype.val (hRepG.inl_inj heq)
      exact congrArg (fun z => z.1) (φ.injective (Subtype.ext hu))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← hbij, Finset.card_image_of_injOn hinj]


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the root of `S'`
is active and below `S'.nodeNext`. -/
theorem replacedValid_root {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    S'.root < S'.nodeNext ∧ S'.nActive.getD S'.root 0 = 1 := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hcnt_pos : 1 ≤ countIntNodes St St.nodeNext := by
    obtain ⟨x0, hx0, ha0, hl0⟩ := hintEx
    have := countIntNodes_lt_of_int St hx0 ⟨ha0, hl0⟩; wr_omega
  have hr := hR.root_and_par
  dsimp only at hr
  by_cases hrt : S.root = t
  · rw [ite_eq_left hrt, ite_eq_left hrt] at hr
    obtain ⟨x0, hx0, ha0, hl0, hc0⟩ := exists_int_of_countIntNodes St St.nodeNext 0 hcnt_pos
    have hnm := hR.node_new x0 hx0 ha0 hl0
    rw [hc0, Nat.add_zero] at hnm
    rw [hr.1]
    exact ⟨by rw [hR.nodeNext_eq]; wr_omega, hnm.2.1⟩
  · rw [ite_eq_right hrt] at hr
    rw [hr.1]
    exact ⟨by rw [hR.nodeNext_eq]; have := hV.root_lt; wr_omega,
           (hR.node_old S.root hV.root_lt hrt).1.trans hV.root_active⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): after the replacement, the field
`active_bin` of `S'.Valid G`. -/
theorem replacedValid_active_bin {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (_ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (_hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ y < S'.capN, S'.nActive.getD y 0 = 0 ∨ S'.nActive.getD y 0 = 1 := by
  have hV := hVA.valid
  intro y hy
  have hy' : y < S.capN := hR.caps.1 ▸ hy
  by_cases hlt0 : y < S.nodeNext
  · by_cases hyt : y = t
    · subst hyt; exact Or.inl hR.node_t_deact.1
    · rw [(hR.node_old y hlt0 hyt).1]; exact hV.active_bin y hy'
  · by_cases hlt1 : y < S'.nodeNext
    · have hc : y - S.nodeNext < countIntNodes St St.nodeNext := by rw [hR.nodeNext_eq] at hlt1; wr_omega
      obtain ⟨x, hx, ha, hl, hcx⟩ := exists_int_of_countIntNodes St St.nodeNext (y - S.nodeNext) hc
      have hnm := hR.node_new x hx ha hl
      have hy_eq : y = S.nodeNext + countIntNodes St x := by wr_omega
      right; rw [hy_eq]; exact hnm.2.1
    · rw [hR.node_hi y (by wr_omega) hy']; exact hV.active_bin y hy'


end MinorDecomp
