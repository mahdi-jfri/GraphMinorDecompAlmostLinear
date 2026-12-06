module

public import MinorDecomp.Lean.SBDReplaceValidTree

/-!
# Validity after replacing a node: the remaining fields (Korhonen, Lemma 8.5)

Second part of the proof of `isReplacedState_valid` (`SBDReplaceValid.lean`): the fields of
`S'.Valid G` about leaves, parent edges, adhesion lists, the arena hypergraph that stores the
torsos, and node sizes.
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

private lemma SuperbranchDecomp.adh_subset_verts {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} (𝒯 : SuperbranchDecomp G) (s t : 𝒯.ι) :
    𝒯.adh s t ⊆ G.verts := by
  intro v hv
  obtain ⟨e, he, he_e, hve⟩ := (HGraph.mem_bd.mp hv).1
  exact HGraph.mem_verts.mpr ⟨e, he_e, hve⟩

private lemma validSLL_eq_slotWalk {hd : ℕ} {nxt : List ℕ} {cap fuel : ℕ} {slots : List ℕ}
    (hsll : ValidSLL hd nxt cap slots) (hcap : cap ≤ fuel) :
    slots = slotWalk nxt fuel hd :=
  slotWalk_eq_of_validSLL hsll hcap

set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `leaf_flag` of `S'.Valid G`.
-/
theorem replacedValid_leaf_flag {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode,
      (S'.nIsLeaf.getD x.1 0 = 1 ↔ S'.activeTree.degree x ≤ 1) ∧
      (S'.nIsLeaf.getD x.1 0 = 0 ∨ S'.nIsLeaf.getD x.1 0 = 1) := by
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  have hdeg_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 :=
    replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  intro z
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · have hlt := hV.active_lt _ u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    have hf := hV.leaf_flag u.1
    rw [hdeg_inl u]; dsimp only [inl]; rw [(hR.node_old _ hlt hne).2.1]; exact hf
  · have hlt := hVt.active_lt _ x.1.2.1 x.1.2.2
    have hl0 : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnm := hR.node_new _ hlt x.1.2.2 hl0
    rw [hdeg_inr x]; dsimp only [inr]; rw [hnm.1, hnm.2.2.1]
    exact ⟨⟨fun h => by wr_omega, fun h => by have := x.2; wr_omega⟩, Or.inl rfl⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `supercubic` of `S'.Valid G`.
-/
theorem replacedValid_supercubic {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode, S'.activeTree.degree x ≤ 1 ∨ 3 ≤ S'.activeTree.degree x := by
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  have hdeg_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 :=
    replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  intro z
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · rw [hdeg_inl u]; exact hV.supercubic u.1
  · rw [hdeg_inr x]; exact hVt.supercubic x.1


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `leaf_mem` of `S'.Valid G`.
-/
theorem replacedValid_leaf_mem {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode, S'.activeTree.degree x ≤ 1 → S'.nLeafEdge.getD x.1 0 ∈ G.edges := by
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  have hdeg_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 :=
    replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  intro z hz
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · rw [hdeg_inl u] at hz
    have hlt := hV.active_lt _ u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    dsimp only [inl]; rw [(hR.node_old _ hlt hne).2.2.1]; exact hV.leaf_mem u.1 hz
  · rw [hdeg_inr x] at hz; have := x.2; wr_omega


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `leaf_inj` of `S'.Valid G`.
-/
theorem replacedValid_leaf_inj {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x y : S'.ActiveNode, S'.activeTree.degree x ≤ 1 → S'.activeTree.degree y ≤ 1 →
      S'.nLeafEdge.getD x.1 0 = S'.nLeafEdge.getD y.1 0 → x = y := by
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  have hdeg_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 :=
    replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  intro z₁ z₂ hz₁ hz₂ heq
  rcases hRepG.cover z₁ with ⟨u₁, rfl⟩ | ⟨x₁, rfl⟩
  · rcases hRepG.cover z₂ with ⟨u₂, rfl⟩ | ⟨x₂, rfl⟩
    · rw [hdeg_inl u₁] at hz₁; rw [hdeg_inl u₂] at hz₂
      have h1 := (hR.node_old _ (hV.active_lt _ u₁.1.2.1 u₁.1.2.2) (fun h => u₁.2 (Subtype.ext h))).2.2.1
      have h2 := (hR.node_old _ (hV.active_lt _ u₂.1.2.1 u₂.1.2.2) (fun h => u₂.2 (Subtype.ext h))).2.2.1
      dsimp only [inl] at heq; rw [h1, h2] at heq
      exact congrArg inl (Subtype.ext (hV.leaf_inj u₁.1 u₂.1 hz₁ hz₂ heq))
    · rw [hdeg_inr x₂] at hz₂; have := x₂.2; wr_omega
  · rw [hdeg_inr x₁] at hz₁; have := x₁.2; wr_omega


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `leaf_surj` of `S'.Valid G`.
-/
theorem replacedValid_leaf_surj {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ e ∈ G.edges, ∃ (x : S'.ActiveNode),
      S'.activeTree.degree x ≤ 1 ∧ S'.nLeafEdge.getD x.1 0 = e := by
  have hV := hVA.valid
  let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  let inl : {u : S.ActiveNode // u ≠ tNode} → S'.ActiveNode := fun u =>
    have hlt : u.1.1 < S.nodeNext := hV.active_lt u.1.1 u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    ⟨u.1.1, hR.caps.1.symm ▸ u.1.2.1, (hR.node_old u.1.1 hlt hne).1.trans u.1.2.2⟩
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  intro e he
  obtain ⟨u, hud, hue⟩ := hV.leaf_surj e he
  have hne : u ≠ tNode := fun h => by rw [h] at hud; have : 2 ≤ S.activeTree.degree tNode := ht_deg; wr_omega
  refine ⟨inl ⟨u, hne⟩, by rw [hdeg_inl]; exact hud, ?_⟩
  dsimp only [inl]
  rw [(hR.node_old _ (hV.active_lt _ u.2.1 u.2.2) (fun h => hne (Subtype.ext h))).2.2.1]; exact hue


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `par_root` of `S'.Valid G`.
-/
theorem replacedValid_par_root {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (_ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (_hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    S'.nParEdge.getD S'.root 0 = 0 := by
  have hV := hVA.valid
  have hr := hR.root_and_par; dsimp only at hr
  by_cases hrt : S.root = t
  · rw [hr.1, ite_eq_left hrt, hr.2.1, ite_eq_left hrt]
  · rw [hr.1, ite_eq_right hrt, (hR.node_old S.root hV.root_lt hrt).2.2.2.2.2.1]; exact hV.par_root


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `par_nonroot` of `S'.Valid
G`. -/
theorem replacedValid_par_nonroot {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode, x.1 ≠ S'.root →
      let te := S'.nParEdge.getD x.1 0
      S'.isActiveTE te ∧
      ∃ (p : S'.ActiveNode), S'.activeTree.Adj x p ∧
        ((S'.hNode.getD (2 * te) 0 = x.1 ∧ S'.hNode.getD (2 * te + 1) 0 = p.1) ∨
         (S'.hNode.getD (2 * te) 0 = p.1 ∧ S'.hNode.getD (2 * te + 1) 0 = x.1)) ∧
        (⟨S'.root, lt_of_lt_of_le (replacedValid_root hVA ht_cap ht_act ht_deg hVAt hR).1 hR.structV.nodeNext_le, (replacedValid_root hVA ht_cap ht_act ht_deg hVAt hR).2⟩ : S'.ActiveNode) ∈
          treeBranch S'.activeTree x p := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hhU_to_leaf : ∀ hU ∈ S.nodeHalfEdges t,
      ∃ l < St.nodeNext, isLeafNode St l ∧
        St.nLeafEdge.getD l 0 = S.hTorsoE.getD hU 0 ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = hU :=
    replacedValid_half_to_leaf hVA ht_cap ht_act ht_deg hVAt hR
  have hrew_iff : ∀ h < 2 * S.teNext,
      (∃ l < St.nodeNext, isLeafNode St l ∧ S.eToH.getD (St.nLeafEdge.getD l 0) 0 = h) ↔
      h ∈ S.nodeHalfEdges t :=
    replacedValid_rewired_iff hVA ht_cap ht_act ht_deg hVAt hR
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
  intro z hz_ne_val
  have hz_ne : z ≠ (⟨S'.root, lt_of_lt_of_le hroot_info.1 hR.structV.nodeNext_le, hroot_info.2⟩ : S'.ActiveNode) :=
    fun h => hz_ne_val (congrArg Subtype.val h)
  wr_set root' : S'.ActiveNode := ⟨S'.root, lt_of_lt_of_le hroot_info.1 hR.structV.nodeNext_le, hroot_info.2⟩
  have hr := hR.root_and_par
  dsimp only at hr
  wr_set rNew := if S.root = t then S.nodeNext else
    let pTe := S.nParEdge.getD t 0
    if S.nodeNext ≤ S'.hNode.getD (2 * pTe) 0 then S'.hNode.getD (2 * pTe) 0
    else S'.hNode.getD (2 * pTe + 1) 0
  obtain ⟨visited, hndV, hlenV, hhdV, hrngV, hclosedV, hparV⟩ := hr.2.2
  -- Every `inr x` lies in `visited` (because `St`'s internal nodes are connected and `rNew ∈ visited`)!
  have hrNew_in : rNew ∈ visited := by
    cases hvs : visited with
    | nil => rw [hvs] at hlenV; simp at hlenV
    | cons a as => rw [hvs, List.headD_cons] at hhdV; rw [hhdV]; exact List.mem_cons_self ..
  have hall_in_vis : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x}, (inr x).1 ∈ visited := by
    have hrNew_rng := hrngV rNew hrNew_in
    have hrNew_cap : rNew < S'.capN := lt_of_lt_of_le hrNew_rng.2 hR.structV.nodeNext_le
    have hrNew_act : S'.nActive.getD rNew 0 = 1 := by
      have hc : rNew - S.nodeNext < countIntNodes St St.nodeNext := by have := hR.nodeNext_eq; wr_omega
      obtain ⟨x0, hx0, ha0, hl0, hcx0⟩ := exists_int_of_countIntNodes St St.nodeNext (rNew - S.nodeNext) hc
      have hnm := hR.node_new x0 hx0 ha0 hl0
      have : rNew = S.nodeNext + countIntNodes St x0 := by wr_omega
      rw [this]; exact hnm.2.1
    have ⟨xR, hxR_eq⟩ : ∃ xR : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x}, inr xR = ⟨rNew, hrNew_cap, hrNew_act⟩ := by
      rcases hRepG.cover ⟨rNew, hrNew_cap, hrNew_act⟩ with ⟨u, hu⟩ | ⟨xR, hxR⟩
      · have hltU := hV.active_lt _ u.1.2.1 u.1.2.2
        have : u.1.1 = rNew := congrArg Subtype.val hu; wr_omega
      · exact ⟨xR, hxR⟩
    intro x
    obtain ⟨p, hp, _⟩ := hVt.isTree.existsUnique_path xR.1 x.1
    -- Walk `p` in `St` stays in internal nodes (by `path_int_in_int` induction) and `visited` is closed!
    have hstep : ∀ (a b : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x}),
        St.activeTree.Adj a.1 b.1 → (inr a).1 ∈ visited → (inr b).1 ∈ visited := by
      intro a b hab ha_vis
      have hab' : S'.activeTree.Adj (inr a) (inr b) := (hRepG.adj_int a b).mpr hab
      obtain ⟨_, te, hte, hor⟩ := hab'
      have hv' := hte_valid' te hte
      have hdllA := hnode_dll' (inr a).1 (inr a).2.1 (inr a).2.2
      have hltA := hVt.active_lt _ a.1.2.1 a.1.2.2
      have hlA : St.nIsLeaf.getD a.1.1 0 = 0 := by
        have h01 := (hVt.leaf_flag a.1).2; have hne1 : St.nIsLeaf.getD a.1.1 0 ≠ 1 := fun h => by
          have := (hVt.leaf_flag a.1).1.mp h; wr_omega
        rcases h01 with h | h <;> wr_omega
      have hltB := hVt.active_lt _ b.1.2.1 b.1.2.2
      have hlB : St.nIsLeaf.getD b.1.1 0 = 0 := by
        have h01 := (hVt.leaf_flag b.1).2; have hne1 : St.nIsLeaf.getD b.1.1 0 ≠ 1 := fun h => by
          have := (hVt.leaf_flag b.1).1.mp h; wr_omega
        rcases h01 with h | h <;> wr_omega
      have hnmB := hR.node_new _ hltB b.1.2.2 hlB
      have hb_ge : S.nodeNext ≤ (inr b).1 := by dsimp only [inr]; rw [hnmB.1]; wr_omega
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm : 2 * te ∈ S'.nodeHalfEdges (inr a).1 := (hdllA.2.2.1 _).mpr
          ⟨⟨hv'.2.2.2.2.2.2.2.1.symm ▸ hte, Or.inl (by rw [hv'.2.2.2.2.2.2.2.1])⟩, h1⟩
        have hy := hclosedV (inr a).1 ha_vis a.1.1 hltA a.1.2.2 hlA rfl (2 * te) hm
        rw [hv'.2.2.2.2.2.1, h2] at hy; exact hy hb_ge
      · have hm : 2 * te + 1 ∈ S'.nodeHalfEdges (inr a).1 := (hdllA.2.2.1 _).mpr
          ⟨⟨hv'.2.2.2.2.2.2.2.2.symm ▸ hte, Or.inr (by rw [hv'.2.2.2.2.2.2.2.2])⟩, h2⟩
        have hy := hclosedV (inr a).1 ha_vis a.1.1 hltA a.1.2.2 hlA rfl (2 * te + 1) hm
        rw [hv'.2.2.2.2.2.2.1, h1] at hy; exact hy hb_ge
    -- Induct along simple path `p` from `xR.1` to `x.1` (every intermediate vertex has degree ≥ 2)
    have hwalk : ∀ {a b : St.ActiveNode} (ha : 2 ≤ St.activeTree.degree a) (hb : 2 ≤ St.activeTree.degree b)
        (q : St.activeTree.Walk a b), q.IsPath → (inr ⟨a, ha⟩).1 ∈ visited → (inr ⟨b, hb⟩).1 ∈ visited := by
      intro a b ha hb q
      induction q with
      | nil => intro _ h; exact h
      | @cons a1 a2 a3 h12 q' ih =>
        intro hqp h1
        cases q' with
        | nil => exact hstep ⟨a1, ha⟩ ⟨a2, hb⟩ h12 h1
        | @cons _ a4 _ h24 q'' =>
          have hne14 : a1 ≠ a4 := fun h => by
            subst h; have hnd := hqp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support q''))
          have ha2 : 2 ≤ St.activeTree.degree a2 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.one_lt_card.mpr ⟨a1, (SimpleGraph.mem_neighborFinset ..).mpr h12.symm,
              a4, (SimpleGraph.mem_neighborFinset ..).mpr h24, hne14⟩
          exact ih ha2 hb hqp.of_cons (hstep ⟨a1, ha⟩ ⟨a2, ha2⟩ h12 h1)
    exact hwalk xR.2 x.2 p hp (by rw [hxR_eq]; exact hrNew_in)
  -- Helper: if `S.root ≠ t`, `rNew`'s parent edge `pTe = S.nParEdge[t]` points to `p_t` with `root' ∈ treeBranch S' rNew (inl p_t)`!
  let rNewNode : S'.ActiveNode := ⟨rNew, lt_of_lt_of_le (hrngV rNew hrNew_in).2 hR.structV.nodeNext_le, by
    have hc : rNew - S.nodeNext < countIntNodes St St.nodeNext := by have := hR.nodeNext_eq; have := hrngV rNew hrNew_in; wr_omega
    obtain ⟨x0, hx0, ha0, hl0, hcx0⟩ := exists_int_of_countIntNodes St St.nodeNext (rNew - S.nodeNext) hc
    have hnm := hR.node_new x0 hx0 ha0 hl0
    have : rNew = S.nodeNext + countIntNodes St x0 := by have := hrngV rNew hrNew_in; wr_omega
    rw [this]; exact hnm.2.1⟩
  have hrNew_par : S.root ≠ t →
      let te := S'.nParEdge.getD rNew 0
      S'.isActiveTE te ∧
      ∃ (p : S'.ActiveNode), S'.activeTree.Adj rNewNode p ∧
      ((S'.hNode.getD (2 * te) 0 = rNew ∧ S'.hNode.getD (2 * te + 1) 0 = p.1) ∨
       (S'.hNode.getD (2 * te) 0 = p.1 ∧ S'.hNode.getD (2 * te + 1) 0 = rNew)) ∧
      root' ∈ treeBranch S'.activeTree rNewNode p := by
    intro hrt_ne
    have hparT := hV.par_nonroot tNode hrt_ne.symm
    obtain ⟨hpte, pT, hadj_tp, hep_tp, hroot_br⟩ := hparT
    wr_set pTe := S.nParEdge.getD t 0
    have hp_ne : pT ≠ tNode := hadj_tp.ne.symm
    have hte'_act : S'.isActiveTE pTe :=
      ⟨hpte.1, by rw [hR.teNext_eq]; have := hpte.2.1; wr_omega, (hR.te_old pTe hpte.2.1).1.trans hpte.2.2⟩
    have hpar_eq : S'.nParEdge.getD rNew 0 = pTe := by rw [hr.2.1, ite_eq_right hrt_ne]
    have hvS := hV.te_valid pTe hpte
    -- One of `2*pTe, 2*pTe+1` was at `t` (hence rewired to `≥ S.nodeNext`, equal to `rNew`) and the other stayed at `pT.1 < S.nodeNext`!
    have heps' : (S'.hNode.getD (2 * pTe) 0 = rNew ∧ S'.hNode.getD (2 * pTe + 1) 0 = pT.1) ∨
        (S'.hNode.getD (2 * pTe) 0 = pT.1 ∧ S'.hNode.getD (2 * pTe + 1) 0 = rNew) := by
      rcases hep_tp with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm0 : 2 * pTe ∈ S.nodeHalfEdges t := (hdll_t.2.2.1 _).mpr
          ⟨⟨hvS.2.2.2.2.2.2.2.1.symm ▸ hpte, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, h0⟩
        have hnt1 : 2 * pTe + 1 ∉ S.nodeHalfEdges t := fun hm1 =>
          hvS.2.2.2.2.1 (h0.trans ((hdll_t.2.2.1 _).mp hm1).2.symm)
        have hp1 := (hR.old_half_pres (2 * pTe + 1) (by have := hpte.2.1; wr_omega) fun l hl hlf heq =>
          hnt1 ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
        obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf (2 * pTe) hm0
        have hrw := hR.rewired_leaf l hl hlf
        have hlopp := leaf_opp_internal hVt hintEx hlf
        have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
        have hge0 : S.nodeNext ≤ S'.hNode.getD (2 * pTe) 0 := by rw [← heq, hrw.2.2.2.2, hnm.1]; wr_omega
        have hr_eq : rNew = S'.hNode.getD (2 * pTe) 0 := by dsimp only [rNew]; rw [ite_eq_right hrt_ne, ite_eq_left hge0]
        left; exact ⟨hr_eq.symm, hp1.trans h1⟩
      · have hm1 : 2 * pTe + 1 ∈ S.nodeHalfEdges t := (hdll_t.2.2.1 _).mpr
          ⟨⟨hvS.2.2.2.2.2.2.2.2.symm ▸ hpte, Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, h1⟩
        have hnt0 : 2 * pTe ∉ S.nodeHalfEdges t := fun hm0 =>
          hvS.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm0).2.trans h1.symm)
        have hp0 := (hR.old_half_pres (2 * pTe) (by have := hpte.2.1; wr_omega) fun l hl hlf heq =>
          hnt0 ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
        have hlt0 : ¬ S.nodeNext ≤ S'.hNode.getD (2 * pTe) 0 := by
          rw [hp0]; have := hvS.1; wr_omega
        have hr_eq : rNew = S'.hNode.getD (2 * pTe + 1) 0 := by dsimp only [rNew]; rw [ite_eq_right hrt_ne, ite_eq_right hlt0]
        right; exact ⟨hp0.trans h0, hr_eq.symm⟩
    rw [hpar_eq]
    refine ⟨hte'_act, inl ⟨pT, hp_ne⟩, ?_, heps', ?_⟩
    · refine ⟨fun h => by have := congrArg Subtype.val h; dsimp only [rNewNode, inl] at this; have := hV.active_lt _ pT.2.1 pT.2.2; have := hrngV rNew hrNew_in; wr_omega,
        pTe, hte'_act, heps'⟩
    · -- `root' = inl S.root ∈ treeBranch S' rNew (inl pT)` by `mem_treeBranch_rewire`!
      have ⟨xR, hxR⟩ : ∃ xR, inr xR = rNewNode := by
        rcases hRepG.cover rNewNode with ⟨u, hu⟩ | ⟨xR, hxR⟩
        · have := hV.active_lt _ u.1.2.1 u.1.2.2; have := congrArg Subtype.val hu; dsimp only [inl, rNewNode] at this; have := hrngV rNew hrNew_in; wr_omega
        · exact ⟨xR, hxR⟩
      have hadj_rx : S'.activeTree.Adj (inl ⟨pT, hp_ne⟩) (inr xR) := by
        rw [hxR]; exact SimpleGraph.Adj.symm ⟨fun h => by have := congrArg Subtype.val h; dsimp only [rNewNode, inl] at this; have := hV.active_lt _ pT.2.1 pT.2.2; have := hrngV rNew hrNew_in; wr_omega,
          pTe, hte'_act, heps'⟩
      obtain ⟨_, huv⟩ := (hRepG.adj_cross ⟨pT, hp_ne⟩ xR).mp hadj_rx
      have hroot_eq : root' = inl ⟨⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩,
          fun h => hrt_ne (congrArg Subtype.val h)⟩ := Subtype.ext (by dsimp only [root', inl]; rw [hr.1, ite_eq_right hrt_ne])
      rw [hroot_eq, ← hxR]
      exact (hRepG.mem_treeBranch_rewire hV.isTree hisTree' hadj_tp huv _).mpr hroot_br
  -- Now handle arbitrary `z ≠ root'`!
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · -- `z = inl u` (`u ≠ tNode`)
    have hlt := hV.active_lt _ u.1.2.1 u.1.2.2
    have hne_t : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    have hpar_eq : S'.nParEdge.getD (inl u).1 0 = S.nParEdge.getD u.1.1 0 :=
      (hR.node_old _ hlt hne_t).2.2.2.2.2.1
    have hu_ne_rootS : u.1.1 ≠ S.root := by
      intro hEq
      have hrt_ne : S.root ≠ t := fun h => hne_t (hEq.trans h)
      apply hz_ne; apply Subtype.ext; dsimp only [inl, root']
      rw [hr.1, ite_eq_right hrt_ne]; exact hEq
    obtain ⟨hpte, pS, hadj_up, hep_up, hroot_br⟩ := hV.par_nonroot u.1 hu_ne_rootS
    wr_set te := S.nParEdge.getD u.1.1 0
    have hvS := hV.te_valid te hpte
    have hte'_act : S'.isActiveTE te :=
      ⟨hpte.1, by rw [hR.teNext_eq]; have := hpte.2.1; wr_omega, (hR.te_old te hpte.2.1).1.trans hpte.2.2⟩
    rw [hpar_eq]
    by_cases hpt : pS = tNode
    · -- `u`'s parent in `S` was `t`! The edge `te` was rewired to `inr v` for some `v`!
      subst hpt
      -- Identify which endpoint was rewired (`≥ S.nodeNext`)
      have ⟨v, hv_adj, hv_ep⟩ : ∃ v : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
          S'.activeTree.Adj (inl u) (inr v) ∧
          ((S'.hNode.getD (2 * te) 0 = u.1.1 ∧ S'.hNode.getD (2 * te + 1) 0 = (inr v).1) ∨
           (S'.hNode.getD (2 * te) 0 = (inr v).1 ∧ S'.hNode.getD (2 * te + 1) 0 = u.1.1)) := by
        rcases hep_up with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hm1 : 2 * te + 1 ∈ S.nodeHalfEdges t := (hdll_t.2.2.1 _).mpr
            ⟨⟨hvS.2.2.2.2.2.2.2.2.symm ▸ hpte, Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, h1⟩
          have hnt0 : 2 * te ∉ S.nodeHalfEdges t := fun hm0 =>
            hvS.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm0).2.trans h1.symm)
          have hp0 := (hR.old_half_pres (2 * te) (by have := hpte.2.1; wr_omega) fun l hl hlf heq =>
            hnt0 ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          have hv' := hte_valid' te hte'_act
          let hw_act : S'.ActiveNode := ⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv'.2.2.1 hR.structV.nodeNext_le, hv'.2.2.2.1⟩
          obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf (2 * te + 1) hm1
          have hrw := hR.rewired_leaf l hl hlf
          have hlopp := leaf_opp_internal hVt hintEx hlf
          have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
          have hge1 : S.nodeNext ≤ S'.hNode.getD (2 * te + 1) 0 := by rw [← heq, hrw.2.2.2.2, hnm.1]; wr_omega
          rcases hRepG.cover hw_act with ⟨u', hu'⟩ | ⟨v, hv_eq⟩
          · have := hV.active_lt _ u'.1.2.1 u'.1.2.2; have := congrArg Subtype.val hu'; dsimp only [inl, hw_act] at this; wr_omega
          · have he1 : S'.hNode.getD (2 * te + 1) 0 = (inr v).1 := (congrArg Subtype.val hv_eq).symm
            exact ⟨v, ⟨hRepG.disj u v, te, hte'_act, Or.inl ⟨hp0.trans h0, he1⟩⟩, Or.inl ⟨hp0.trans h0, he1⟩⟩
        · have hm0 : 2 * te ∈ S.nodeHalfEdges t := (hdll_t.2.2.1 _).mpr
            ⟨⟨hvS.2.2.2.2.2.2.2.1.symm ▸ hpte, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, h0⟩
          have hnt1 : 2 * te + 1 ∉ S.nodeHalfEdges t := fun hm1 =>
            hvS.2.2.2.2.1 (h0.trans ((hdll_t.2.2.1 _).mp hm1).2.symm)
          have hp1 := (hR.old_half_pres (2 * te + 1) (by have := hpte.2.1; wr_omega) fun l hl hlf heq =>
            hnt1 ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
          have hv' := hte_valid' te hte'_act
          let hw_act : S'.ActiveNode := ⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le hv'.1 hR.structV.nodeNext_le, hv'.2.1⟩
          obtain ⟨l, hl, hlf, _, heq⟩ := hhU_to_leaf (2 * te) hm0
          have hrw := hR.rewired_leaf l hl hlf
          have hlopp := leaf_opp_internal hVt hintEx hlf
          have hnm := hR.node_new _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
          have hge0 : S.nodeNext ≤ S'.hNode.getD (2 * te) 0 := by rw [← heq, hrw.2.2.2.2, hnm.1]; wr_omega
          rcases hRepG.cover hw_act with ⟨u', hu'⟩ | ⟨v, hv_eq⟩
          · have := hV.active_lt _ u'.1.2.1 u'.1.2.2; have := congrArg Subtype.val hu'; dsimp only [inl, hw_act] at this; wr_omega
          · have he0 : S'.hNode.getD (2 * te) 0 = (inr v).1 := (congrArg Subtype.val hv_eq).symm
            exact ⟨v, ⟨hRepG.disj u v, te, hte'_act, Or.inr ⟨he0, hp1.trans h1⟩⟩, Or.inr ⟨he0, hp1.trans h1⟩⟩
      refine ⟨hte'_act, inr v, hv_adj, hv_ep, ?_⟩
      -- `root' ∈ treeBranch S' (inl u) (inr v)`:
      by_cases hrt : S.root = t
      · -- `root'` is an `inr`-node; `inl u ~ inr v`, and the internal subtree `inr` is connected,
        -- so `root'` is reachable from `inr v` inside `inr` (avoiding `s(inl u, inr v)`)!
        have ⟨xR, hxR⟩ : ∃ xR, inr xR = root' := by
          rcases hRepG.cover root' with ⟨w, hw⟩ | ⟨xR, hxR⟩
          · have := hV.active_lt _ w.1.2.1 w.1.2.2
            have := congrArg Subtype.val hw; dsimp only [inl, root'] at this
            rw [hr.1, ite_eq_left hrt] at this; dsimp only [rNew] at this; rw [ite_eq_left hrt] at this; wr_omega
          · exact ⟨xR, hxR⟩
        rw [← hxR]
        obtain ⟨p, hp, _⟩ := hVt.isTree.existsUnique_path v.1 xR.1
        -- Lift `p` to an `inr`-walk in `S'` (which never hits `inl u`, so avoids `s(inl u, inr v)`)!
        have hlift : ∀ {a b : St.ActiveNode} (ha : 2 ≤ St.activeTree.degree a) (hb : 2 ≤ St.activeTree.degree b)
            (q : St.activeTree.Walk a b), q.IsPath →
            ∃ q' : S'.activeTree.Walk (inr ⟨a, ha⟩) (inr ⟨b, hb⟩),
              ∀ e ∈ q'.edges, e ≠ s(inl u, inr v) := by
          intro a b ha hb q
          induction q with
          | nil => intro _; exact ⟨SimpleGraph.Walk.nil, fun _ hm => (List.not_mem_nil hm).elim⟩
          | @cons a1 a2 a3 h12 q' ih =>
            intro hqp
            cases q' with
            | nil =>
              refine ⟨SimpleGraph.Walk.cons ((hRepG.adj_int ⟨a1, ha⟩ ⟨a2, hb⟩).mpr h12) SimpleGraph.Walk.nil,
                fun e he => ?_⟩
              simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
              subst he; intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
              · exact hRepG.disj u _ h.symm
              · exact hRepG.disj u _ h.symm
            | @cons _ a4 _ h24 q'' =>
              have hne14 : a1 ≠ a4 := fun h => by
                subst h; have hnd := hqp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support q''))
              have ha2 : 2 ≤ St.activeTree.degree a2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.one_lt_card.mpr ⟨a1, (SimpleGraph.mem_neighborFinset ..).mpr h12.symm,
                  a4, (SimpleGraph.mem_neighborFinset ..).mpr h24, hne14⟩
              obtain ⟨q2, hq2⟩ := ih ha2 hb hqp.of_cons
              refine ⟨SimpleGraph.Walk.cons ((hRepG.adj_int ⟨a1, ha⟩ ⟨a2, ha2⟩).mpr h12) q2, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | he'
              · intro hEq
                rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
                · exact hRepG.disj u _ h.symm
                · exact hRepG.disj u _ h.symm
              · exact hq2 e he'
        obtain ⟨q', hq'⟩ := hlift v.2 xR.2 p hp
        exact mem_treeBranch_of_walk_avoid hisTree' hv_adj q' (adj_mem_treeBranch hisTree' hv_adj) hq'
      · -- `S.root ≠ t`: `root' = inl S.root`, and `S.root ∉ treeBranch S t u` (since `S.root ∈ treeBranch S u t`),
        -- so `inl S.root ∉ treeBranch S' (inr v) (inl u)` by `mem_treeBranch_rewire`, hence `∈ treeBranch S' (inl u) (inr v)`!
        obtain ⟨htu, huv⟩ := (hRepG.adj_cross u v).mp hv_adj
        have hroot_eq : root' = inl ⟨⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩,
            fun h => hrt (congrArg Subtype.val h)⟩ := Subtype.ext (by dsimp only [root', inl]; rw [hr.1, ite_eq_right hrt])
        rw [hroot_eq]
        have hnot_rev : inl ⟨⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩,
            fun h => hrt (congrArg Subtype.val h)⟩ ∉ treeBranch S'.activeTree (inr v) (inl u) := by
          rw [hRepG.mem_treeBranch_rewire hV.isTree hisTree' htu huv]
          exact fun hm => notMem_treeBranch_symm hroot_br hm
        exact (mem_treeBranch_or_symm hisTree' hv_adj _).resolve_right hnot_rev
    · -- `pS ≠ tNode`: edge `(u, pS)` is completely external!
      have hp_ne : pS ≠ tNode := hpt
      have hnot_t : 2 * te ∉ S.nodeHalfEdges t ∧ 2 * te + 1 ∉ S.nodeHalfEdges t := by
        constructor <;> intro hm
        · have hnd := ((hdll_t.2.2.1 _).mp hm).2
          rcases hep_up with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact hne_t (h0.symm.trans hnd)
          · exact hp_ne (Subtype.ext (h0.symm.trans hnd))
        · have hnd := ((hdll_t.2.2.1 _).mp hm).2
          rcases hep_up with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact hp_ne (Subtype.ext (h1.symm.trans hnd))
          · exact hne_t (h1.symm.trans hnd)
      have hp0 := (hR.old_half_pres (2 * te) (by have := hpte.2.1; wr_omega) fun l hl hlf heq =>
        hnot_t.1 ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
      have hp1 := (hR.old_half_pres (2 * te + 1) (by have := hpte.2.1; wr_omega) fun l hl hlf heq =>
        hnot_t.2 ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
      have hadj' : S'.activeTree.Adj (inl u) (inl ⟨pS, hp_ne⟩) := (hRepG.adj_ext u ⟨pS, hp_ne⟩).mpr hadj_up
      refine ⟨hte'_act, inl ⟨pS, hp_ne⟩, hadj', by dsimp only [inl]; rw [hp0, hp1]; exact hep_up, ?_⟩
      by_cases hrt : S.root = t
      · -- `root'` is an `inr`-node; in `S`, `t = S.root ∈ treeBranch S u pS`, so `root' ∈ treeBranch S' (inl u) (inl pS)`!
        have ⟨xR, hxR⟩ : ∃ xR, inr xR = root' := by
          rcases hRepG.cover root' with ⟨w, hw⟩ | ⟨xR, hxR⟩
          · have := hV.active_lt _ w.1.2.1 w.1.2.2
            have := congrArg Subtype.val hw; dsimp only [inl, root'] at this
            rw [hr.1, ite_eq_left hrt] at this; dsimp only [rNew] at this; rw [ite_eq_left hrt] at this; wr_omega
          · exact ⟨xR, hxR⟩
        -- If `root'` were in `treeBranch S' (inl pS) (inl u)`, projecting a walk `inl u ↝ inr xR` avoiding
        -- `(inl u, inl pS)` via `walk_projT_avoid` gives `t ∈ treeBranch S pS u`, contradicting `t ∈ treeBranch S u pS`!
        by_contra hnot
        have hother := (mem_treeBranch_or_symm hisTree' hadj' root').resolve_left hnot
        obtain ⟨q, hq⟩ := exists_walk_avoid_of_mem_treeBranch hisTree' hadj'.symm hother
        obtain ⟨qT, hqT⟩ := hRepG.walk_projT_avoid hp_ne u.2 q hq
        have hpt_r : hRepG.projT root' = tNode := by rw [← hxR]; exact hRepG.projT_inr xR
        have ht_in : tNode ∈ treeBranch S.activeTree pS u.1 :=
          mem_treeBranch_of_walk_avoid hV.isTree hadj_up.symm
            (qT.copy (hRepG.projT_inl u) hpt_r) (adj_mem_treeBranch hV.isTree hadj_up.symm)
            (fun e he => hqT e (by rwa [SimpleGraph.Walk.edges_copy] at he))
        have ht_eq : (⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩ : S.ActiveNode) = tNode :=
          Subtype.ext hrt
        rw [ht_eq] at hroot_br
        exact notMem_treeBranch_symm hroot_br ht_in
      · have hroot_eq : root' = inl ⟨⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩,
            fun h => hrt (congrArg Subtype.val h)⟩ := Subtype.ext (by dsimp only [root', inl]; rw [hr.1, ite_eq_right hrt])
        rw [hroot_eq]
        exact (hRepG.mem_treeBranch_ext hV.isTree hisTree' hadj_up _).mpr hroot_br
  · -- `z = inr x`: `z.1 ∈ visited`! By strong induction on index `i` in `visited`!
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem (hall_in_vis x)
    have hbfs_ok : ∀ (i : ℕ) (hi : i < visited.length)
        (hz_cap : visited[i]'hi < S'.capN) (hz_act : S'.nActive.getD (visited[i]'hi) 0 = 1),
        (⟨visited[i]'hi, hz_cap, hz_act⟩ : S'.ActiveNode) ≠ root' →
        let te := S'.nParEdge.getD (visited[i]'hi) 0
        S'.isActiveTE te ∧
        ∃ (p : S'.ActiveNode), S'.activeTree.Adj ⟨visited[i]'hi, hz_cap, hz_act⟩ p ∧
          ((S'.hNode.getD (2 * te) 0 = visited[i]'hi ∧ S'.hNode.getD (2 * te + 1) 0 = p.1) ∨
           (S'.hNode.getD (2 * te) 0 = p.1 ∧ S'.hNode.getD (2 * te + 1) 0 = visited[i]'hi)) ∧
          root' ∈ treeBranch S'.activeTree ⟨visited[i]'hi, hz_cap, hz_act⟩ p := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi hz_cap hz_act hne_r
        by_cases hi0 : i = 0
        · subst hi0
          have hhead0 : ∀ (l : List ℕ) (hl : 0 < l.length), l.headD 0 = l[0]'hl := fun l hl => by
            cases l with
            | nil => simp at hl
            | cons a as => rfl
          have hzi_eq : visited[0]'hi = rNew := (hhead0 visited hi).symm.trans hhdV
          have hrt_ne : S.root ≠ t := by
            intro hrt
            apply hne_r; apply Subtype.ext; dsimp only [root']
            rw [hr.1, ite_eq_left hrt, hzi_eq]
          have hpR := hrNew_par hrt_ne
          have hsub_eq : (⟨visited[0]'hi, hz_cap, hz_act⟩ : S'.ActiveNode) = rNewNode :=
            Subtype.ext hzi_eq
          obtain ⟨h1, p, ha, he, hb⟩ := hpR
          refine ⟨hzi_eq.symm ▸ h1, p, hsub_eq.symm ▸ ha, hzi_eq.symm ▸ he, hsub_eq.symm ▸ hb⟩
        · have hi1 : 1 ≤ i := by wr_omega
          obtain ⟨hte_lo, hte_hi, j, hj, h, hh_mem, hh_edge, hh_opp⟩ := hparV i hi hi1
          wr_set zj := visited[j]'(Nat.lt_trans hj hi)
          have hzj_rng := hrngV zj (List.getElem_mem _)
          have hzj_cap : zj < S'.capN := lt_of_lt_of_le hzj_rng.2 hR.structV.nodeNext_le
          have hzj_act : S'.nActive.getD zj 0 = 1 := by
            have hc : zj - S.nodeNext < countIntNodes St St.nodeNext := by have := hR.nodeNext_eq; wr_omega
            obtain ⟨x0, hx0, ha0, hl0, hcx0⟩ := exists_int_of_countIntNodes St St.nodeNext (zj - S.nodeNext) hc
            have hnm := hR.node_new x0 hx0 ha0 hl0
            have : zj = S.nodeNext + countIntNodes St x0 := by wr_omega
            rw [this]; exact hnm.2.1
          have hdllJ := hnode_dll' zj hzj_cap hzj_act
          have hactH := (hdllJ.2.2.1 h).mp hh_mem
          have hte_act : S'.isActiveTE (S'.nParEdge.getD (visited[i]'hi) 0) := hh_edge ▸ hactH.1.1
          have hv' := hte_valid' _ hte_act
          have hne_ij : (⟨visited[i]'hi, hz_cap, hz_act⟩ : S'.ActiveNode) ≠ ⟨zj, hzj_cap, hzj_act⟩ := by
            intro heq; have hval : visited[i]'hi = visited[j]'(Nat.lt_trans hj hi) := congrArg Subtype.val heq
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndV) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, Nat.lt_trans hj hi⟩) hval)
            dsimp only at this; wr_omega
          have heps : (S'.hNode.getD (2 * S'.nParEdge.getD (visited[i]'hi) 0) 0 = visited[i]'hi ∧
              S'.hNode.getD (2 * S'.nParEdge.getD (visited[i]'hi) 0 + 1) 0 = zj) ∨
            (S'.hNode.getD (2 * S'.nParEdge.getD (visited[i]'hi) 0) 0 = zj ∧
              S'.hNode.getD (2 * S'.nParEdge.getD (visited[i]'hi) 0 + 1) 0 = visited[i]'hi) := by
            rcases hactH.1.2 with c | c
            · right; rw [hh_edge] at c
              exact ⟨(congrArg (fun k => S'.hNode.getD k 0) c).symm.trans hactH.2,
                by rw [← hv'.2.2.2.2.2.1, ← congrArg (fun k => S'.hOpp.getD k 0) c, hh_opp]⟩
            · left; rw [hh_edge] at c
              exact ⟨by rw [← hv'.2.2.2.2.2.2.1, ← congrArg (fun k => S'.hOpp.getD k 0) c, hh_opp],
                (congrArg (fun k => S'.hNode.getD k 0) c).symm.trans hactH.2⟩
          have hadj_ij : S'.activeTree.Adj ⟨visited[i]'hi, hz_cap, hz_act⟩ ⟨zj, hzj_cap, hzj_act⟩ :=
            ⟨hne_ij, _, hte_act, heps⟩
          refine ⟨hte_act, ⟨zj, hzj_cap, hzj_act⟩, hadj_ij, heps, ?_⟩
          -- Prove `root' ∈ treeBranch S' zi zj`:
          by_cases hjr : (⟨zj, hzj_cap, hzj_act⟩ : S'.ActiveNode) = root'
          · rw [← hjr]; exact adj_mem_treeBranch hisTree' hadj_ij
          · obtain ⟨_, pj, hadj_jp, hep_jp, hroot_jp⟩ := ih j hj (Nat.lt_trans hj hi) hzj_cap hzj_act hjr
            have hpj_ne_zi : pj ≠ ⟨visited[i]'hi, hz_cap, hz_act⟩ := by
              intro hEq
              by_cases hj0 : j = 0
              · subst hj0
                have hhead0 : ∀ (l : List ℕ) (hl : 0 < l.length), l.headD 0 = l[0]'hl := fun l hl => by
                  cases l with
                  | nil => simp at hl
                  | cons a as => rfl
                have hzj_r : visited[0]'(Nat.lt_trans hj hi) = rNew := (hhead0 visited (Nat.lt_trans hj hi)).symm.trans hhdV
                have hrt_ne : S.root ≠ t := by
                  intro hrt; apply hjr; apply Subtype.ext; dsimp only [root', zj]
                  rw [hr.1, ite_eq_left hrt, hzj_r]
                have hpR := hrNew_par hrt_ne
                have hzi_ge := (hrngV _ (List.getElem_mem hi)).1
                -- `S'.nParEdge[rNew] = S.nParEdge[t] < S.teNext`; its other endpoint `pj` is `< S.nodeNext`!
                have hpte := (hV.par_nonroot tNode hrt_ne.symm).1
                dsimp only [tNode] at hpte
                have hpar_r : S'.nParEdge.getD zj 0 = S.nParEdge.getD t 0 := by
                  dsimp only [zj]; rw [hzj_r, hr.2.1, ite_eq_right hrt_ne]
                have hval_eq : pj.1 = visited[i]'hi := congrArg Subtype.val hEq
                rw [hpar_r] at hep_jp
                have hvS := hV.te_valid _ hpte
                -- Both endpoints of `pTe` can't be `≥ S.nodeNext`!
                have hnb : 2 * S.nParEdge.getD t 0 ∉ S.nodeHalfEdges t ∨ 2 * S.nParEdge.getD t 0 + 1 ∉ S.nodeHalfEdges t := by
                  by_contra hb; push Not at hb
                  exact hvS.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hb.1).2.trans ((hdll_t.2.2.1 _).mp hb.2).2.symm)
                rcases hnb with hnt | hnt
                · have hp0 := (hR.old_half_pres (2 * S.nParEdge.getD t 0) (by have := hpte.2.1; wr_omega)
                    fun l hl hlf heq => hnt ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
                  have := hvS.1; have := hzj_rng.1
                  rcases hep_jp with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [hp0] at a <;> wr_omega
                · have hp1 := (hR.old_half_pres (2 * S.nParEdge.getD t 0 + 1) (by have := hpte.2.1; wr_omega)
                    fun l hl hlf heq => hnt ((hrew_iff _ (by have := hpte.2.1; wr_omega)).mp ⟨l, hl, hlf, heq⟩)).1
                  have := hvS.2.2.1; have := hzj_rng.1
                  rcases hep_jp with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [hp1] at b <;> wr_omega
              · -- `1 ≤ j`: `S'.nParEdge[zj]` connects `zj` to `visited[k]` for some `k < j < i`!
                obtain ⟨_, _, k, hk, hk_h, hk_hm, hk_he, hk_ho⟩ := hparV j (Nat.lt_trans hj hi) (by wr_omega)
                have hzk_rng := hrngV _ (List.getElem_mem (Nat.lt_trans hk (Nat.lt_trans hj hi)))
                have hzk_cap : visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi)) < S'.capN :=
                  lt_of_lt_of_le hzk_rng.2 hR.structV.nodeNext_le
                have hzk_act : S'.nActive.getD (visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi))) 0 = 1 := by
                  have hc : visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi)) - S.nodeNext < countIntNodes St St.nodeNext := by
                    have := hR.nodeNext_eq; wr_omega
                  obtain ⟨x0, hx0, ha0, hl0, hcx0⟩ := exists_int_of_countIntNodes St St.nodeNext _ hc
                  have hnm := hR.node_new x0 hx0 ha0 hl0
                  have : visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi)) = S.nodeNext + countIntNodes St x0 := by wr_omega
                  rw [this]; exact hnm.2.1
                have hdllK := hnode_dll' _ hzk_cap hzk_act
                have hactK := (hdllK.2.2.1 hk_h).mp hk_hm
                have hteK : S'.isActiveTE (S'.nParEdge.getD zj 0) := hk_he ▸ hactK.1.1
                have hvK := hte_valid' _ hteK
                -- The endpoints of `S'.nParEdge[zj]` are `{visited[k], zj}`, so `pj.1 = visited[k]`!
                have hpk : pj.1 = visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi)) := by
                  have hne_zk : visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi)) ≠ zj := fun h => by
                    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndV)
                      (a₁ := ⟨k, Nat.lt_trans hk (Nat.lt_trans hj hi)⟩) (a₂ := ⟨j, Nat.lt_trans hj hi⟩) h)
                    dsimp only at this; wr_omega
                  rcases hactK.1.2 with c | c
                  · rw [hk_he] at c
                    have h0 := (congrArg (fun m => S'.hNode.getD m 0) c).symm.trans hactK.2
                    have h1 : S'.hNode.getD (2 * S'.nParEdge.getD zj 0 + 1) 0 = zj := by
                      rw [← hvK.2.2.2.2.2.1, ← congrArg (fun m => S'.hOpp.getD m 0) c, hk_ho]
                    rcases hep_jp with ⟨a, b⟩ | ⟨a, b⟩
                    · exact (hne_zk (h0.symm.trans a)).elim
                    · exact a.symm.trans h0
                  · rw [hk_he] at c
                    have h1 := (congrArg (fun m => S'.hNode.getD m 0) c).symm.trans hactK.2
                    have h0 : S'.hNode.getD (2 * S'.nParEdge.getD zj 0) 0 = zj := by
                      rw [← hvK.2.2.2.2.2.2.1, ← congrArg (fun m => S'.hOpp.getD m 0) c, hk_ho]
                    rcases hep_jp with ⟨a, b⟩ | ⟨a, b⟩
                    · exact b.symm.trans h1
                    · exact (hne_zk (h1.symm.trans b)).elim
                have hik : visited[i]'hi = visited[k]'(Nat.lt_trans hk (Nat.lt_trans hj hi)) :=
                  (congrArg Subtype.val hEq).symm.trans hpk
                have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndV)
                  (a₁ := ⟨i, hi⟩) (a₂ := ⟨k, Nat.lt_trans hk (Nat.lt_trans hj hi)⟩) hik)
                dsimp only at this; wr_omega
            obtain ⟨q, hq⟩ := exists_walk_avoid_of_mem_treeBranch hisTree' hadj_jp hroot_jp
            have hnot_zj : (⟨zj, hzj_cap, hzj_act⟩ : S'.ActiveNode) ∉ q.support := by
              intro hm
              have hzj_in : (⟨zj, hzj_cap, hzj_act⟩ : S'.ActiveNode) ∈ treeBranch S'.activeTree ⟨zj, hzj_cap, hzj_act⟩ pj :=
                mem_treeBranch_of_walk_avoid hisTree' hadj_jp (q.takeUntil _ hm)
                  (adj_mem_treeBranch hisTree' hadj_jp)
                  (fun e he => hq e (SimpleGraph.Walk.edges_takeUntil_subset_edges q hm he))
              exact notMem_treeBranch_symm hzj_in (adj_mem_treeBranch hisTree' hadj_jp.symm)
            refine mem_treeBranch_of_walk_avoid hisTree' hadj_ij (SimpleGraph.Walk.cons hadj_jp q)
              (adj_mem_treeBranch hisTree' hadj_ij) fun e he => ?_
            rcases List.mem_cons.mp he with rfl | he'
            · intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hadj_ij.ne h1.symm
              · exact hpj_ne_zi h2
            · intro hEq
              exact hnot_zj (q.snd_mem_support_of_mem_edges (hEq ▸ he'))
    have hz_sub : (⟨visited[idx]'hidx, hidx_eq.symm ▸ (inr x).2.1, hidx_eq.symm ▸ (inr x).2.2⟩ : S'.ActiveNode) = inr x :=
      Subtype.ext hidx_eq
    have hres := hbfs_ok idx hidx (hidx_eq.symm ▸ (inr x).2.1) (hidx_eq.symm ▸ (inr x).2.2) (hz_sub.symm ▸ hz_ne)
    obtain ⟨h1, p, ha, he, hb⟩ := hres
    exact ⟨hidx_eq ▸ h1, p, hz_sub ▸ ha, hidx_eq ▸ he, hz_sub ▸ hb⟩


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `adh_sll` of `S'.Valid G`. -/
theorem replacedValid_adh_sll {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ te, S'.isActiveTE te →
      ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S'.teAdhSlots te) ∧
      (S'.teAdhSlots te).length = S'.teAdhLen.getD te 0 ∧
      ((S'.teAdhSlots te).map (fun a => S'.aVert.getD a 0)).Nodup ∧
      ∀ a ∈ S'.teAdhSlots te, S'.aVert.getD a 0 < S'.capVG := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hte_class : ∀ te, S'.isActiveTE te →
      (te < S.teNext ∧ S.isActiveTE te) ∨
      (∃ te_t < St.teNext, isIntTE St te_t ∧ te = S.teNext + countIntEdges St te_t) :=
    replacedValid_te_class hVA ht_cap ht_act ht_deg hVAt hR
  let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  intro te hte
  rcases hte_class te hte with ⟨hlt, hactS⟩ | ⟨te_t, hte_t, hint, rfl⟩
  · have hsll := hV.adh_sll te hactS
    have ho := hR.te_old te hlt
    have hvalid : ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S.teAdhSlots te) := by
      rw [ho.2.1]
      refine ⟨hsll.1.nodup, fun s hs => ⟨(hsll.1.bounds s hs).1, by rw [hR.adhNext_eq]; have := (hsll.1.bounds s hs).2; wr_omega⟩,
        hsll.1.head_eq, fun j hj => ?_, fun hne => ?_⟩
      · rw [(hR.adh_old _ (hsll.1.bounds _ (List.getElem_mem (by wr_omega))).2).2]; exact hsll.1.step j hj
      · rw [(hR.adh_old _ (hsll.1.bounds _ (List.getLast_mem hne)).2).2]; exact hsll.1.last_zero hne
    have hsl_eq : S'.teAdhSlots te = S.teAdhSlots te :=
      (validSLL_eq_slotWalk (hvalid.weaken hR.structV.adhNext_le) (le_refl _)).symm
    rw [hsl_eq, ho.2.2.1]
    have hmap : (S.teAdhSlots te).map (fun a => S'.aVert.getD a 0) = (S.teAdhSlots te).map (fun a => S.aVert.getD a 0) :=
      List.map_congr_left fun s hs => (hR.adh_old s (hsll.1.bounds s hs).2).1
    refine ⟨hvalid, hsll.2.1, by rw [hmap]; exact hsll.2.2.1, fun a ha => by
      rw [(hR.adh_old a (hsll.1.bounds a ha).2).1, hR.caps.2.2.2.1]; exact hsll.2.2.2 a ha⟩
  · have htn := hR.te_new te_t hte_t hint
    obtain ⟨dstSlots, hsllD, hlenD, hmapD⟩ := htn.2.2.2.2.2.2.2.2.1
    have hsl_eq : S'.teAdhSlots (S.teNext + countIntEdges St te_t) = dstSlots :=
      (validSLL_eq_slotWalk (hsllD.weaken hR.structV.adhNext_le) (le_refl _)).symm
    have hsllSt := hVt.adh_sll te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
    -- Every `St.aVert[s]` (`s ∈ St.teAdhSlots te_t`) belongs to `S.torsoVertSet t` (via `hVAt.adh_eq`!),
    -- where `S.vGlob` is injective and maps into `< S.capVG`!
    have hv_in_torso : ∀ s ∈ St.teAdhSlots te_t, St.aVert.getD s 0 ∈ S.torsoVertSet t := by
      intro s hs
      have hadh_t := hVAt.adh_eq te_t ⟨hint.1, hint.2.1, hint.2.2.1⟩
      have hmem : St.aVert.getD s 0 ∈ ((St.teAdhSlots te_t).map (fun a => St.aVert.getD a 0)).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [hadh_t] at hmem
      have := SuperbranchDecomp.adh_subset_verts (hVt.toSBD) _ _ hmem
      rwa [SBDState.torsoHGraph_verts] at this
    have hndD : (dstSlots.map fun a => S'.aVert.getD a 0).Nodup := by
      rw [hmapD, List.nodup_reverse]
      have h1 : ((St.teAdhSlots te_t).map fun s => S.vGlob.getD (St.aVert.getD s 0) 0) =
          ((St.teAdhSlots te_t).map fun s => St.aVert.getD s 0).map (fun lv => S.vGlob.getD lv 0) := by
        rw [List.map_map]; rfl
      rw [h1]
      exact hsllSt.2.2.1.map_on fun v₁ hv₁ v₂ hv₂ heq => by
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hv₁
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hv₂
        exact hV.arena_vGlob_inj tNode ht_deg _ (hv_in_torso s₁ hs₁) _ (hv_in_torso s₂ hs₂) heq
    rw [hsl_eq, htn.2.2.2.2.2.2.2.1]
    refine ⟨hsllD, hlenD, hndD, fun a ha => ?_⟩
    have hmem : S'.aVert.getD a 0 ∈ (dstSlots.map fun s => S'.aVert.getD s 0) := List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hmapD, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨s, hs, heq⟩ := hmem
    rw [← heq, hR.caps.2.2.2.1]
    obtain ⟨e, he_t, hlv⟩ := HGraph.mem_edgeVerts.mp (hv_in_torso s hs)
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he_t)
    exact (hV.arena_verts_lt _ (hV.arena_edge_of_half tNode ht_deg h hh).1 _ hlv).2


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `arena_edge_of_half` of
`S'.Valid G`. -/
theorem replacedValid_arena_edge_of_half {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode, 2 ≤ S'.activeTree.degree x →
      ∀ h ∈ S'.nodeHalfEdges x.1,
        let he := S'.hTorsoE.getD h 0
        he ∈ S'.hg.toHGraph.edges ∧ S'.eToH.getD he 0 = h ∧
        (S'.hg.toHGraph.inc he).image (fun lv => S'.vGlob.getD lv 0) =
          ((S'.teAdhSlots (S'.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0)).toFinset := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hleaf_to_hU : ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU :=
    replacedValid_leaf_to_half hVA ht_cap ht_act ht_deg hVAt hR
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
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  intro z hz h hh
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · rw [hdeg_inl u] at hz
    have hlt := hV.active_lt _ u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h' => u.2 (Subtype.ext h')
    have hdllU := hV.node_dll u.1.1 u.1.2.1 u.1.2.2
    have hno_rew : ∀ h' ∈ S.nodeHalfEdges u.1.1,
        ∀ l < St.nodeNext, isLeafNode St l → S.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h' := by
      intro h' hh' l hl hlf heq
      have hht := (hleaf_to_hU l hl hlf).2.1; rw [heq] at hht
      exact hne (((hdllU.2.2.1 h').mp hh').2.symm.trans ((hdll_t.2.2.1 h').mp hht).2)
    have hhe_eq : S'.nodeHalfEdges u.1.1 = S.nodeHalfEdges u.1.1 := by
      have hvalid : ValidDLL (S'.nEdgeHead.getD u.1.1 0) S'.hPrev S'.hNext (2 * S'.teNext) (S.nodeHalfEdges u.1.1) := by
        rw [(hR.node_old u.1.1 hlt hne).2.2.2.2.2.2]
        refine validDLL_of_eq (validDLL_weaken_bound hdllU.1 (by rw [hR.teNext_eq]; wr_omega)) fun s hs => ?_
        have hp := hR.old_half_pres s (hdllU.1.bounds s hs).2 (hno_rew s hs)
        exact ⟨hp.2.2.1, hp.2.2.2⟩
      exact (validSLL_eq_slotWalk (hvalid.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    dsimp only [inl] at hh; rw [hhe_eq] at hh
    have haS := hV.arena_edge_of_half u.1 hz h hh
    have hp := hR.old_half_pres h (hdllU.1.bounds h hh).2 (hno_rew h hh)
    have hno_e : ∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ≠ S.hTorsoE.getD h 0 := by
      intro l hl hlf heq
      exact hno_rew h hh l hl hlf (by rw [heq, haS.2.1])
    have hhg := hR.old_hg_pres _ haS.1 hno_e
    have hact := (hdllU.2.2.1 h).mp hh
    have ho := hR.te_old _ hact.1.1.2.1
    have hhe_te : S'.hEdge.getD h 0 = S.hEdge.getD h 0 := by
      rcases hact.1.2 with c | c
      · rw [c]; exact ho.2.2.2.2.2.1.trans (by rw [← c])
      · rw [c]; exact ho.2.2.2.2.2.2.trans (by rw [← c])
    have hsll_old := hV.adh_sll _ hact.1.1
    have hadh_slots_eq : S'.teAdhSlots (S.hEdge.getD h 0) = S.teAdhSlots (S.hEdge.getD h 0) := by
      have hvalid : ValidSLL (S'.teAdhHead.getD (S.hEdge.getD h 0) 0) S'.aNext S'.adhNext (S.teAdhSlots (S.hEdge.getD h 0)) := by
        rw [ho.2.1]
        refine ⟨hsll_old.1.nodup, fun s hs => ⟨(hsll_old.1.bounds s hs).1, by rw [hR.adhNext_eq]; have := (hsll_old.1.bounds s hs).2; wr_omega⟩,
          hsll_old.1.head_eq, fun j hj => ?_, fun hne' => ?_⟩
        · rw [(hR.adh_old _ (hsll_old.1.bounds _ (List.getElem_mem (by wr_omega))).2).2]; exact hsll_old.1.step j hj
        · rw [(hR.adh_old _ (hsll_old.1.bounds _ (List.getLast_mem hne')).2).2]; exact hsll_old.1.last_zero hne'
      exact (validSLL_eq_slotWalk (hvalid.weaken hR.structV.adhNext_le) (le_refl _)).symm
    dsimp only
    rw [hp.2.1, hhe_te, hadh_slots_eq]
    refine ⟨hhg.1, hhg.2.2.trans haS.2.1, ?_⟩
    rw [hhg.2.1]
    have h1 : (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S'.vGlob.getD lv 0) =
        (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S.vGlob.getD lv 0) :=
      Finset.image_congr fun lv hlv => hR.vGlob_old lv (hV.arena_verts_lt _ haS.1 lv hlv).1
    have h2 : (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0) =
        (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0) :=
      List.map_congr_left fun a ha => (hR.adh_old a (hsll_old.1.bounds a ha).2).1
    rw [h1, h2]; exact haS.2.2
  · -- `z = inr x`: `h` is either a copied internal half-edge of `x` or a rewired leaf half-edge!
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
    rcases (hiffX h).mp hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩
    · have htn := hR.te_new te hte hint
      have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
      obtain ⟨dstSlots, hsllD, _, hmapD⟩ := htn.2.2.2.2.2.2.2.2.1
      have hsl_eq : S'.teAdhSlots (S.teNext + countIntEdges St te) = dstSlots :=
        (validSLL_eq_slotWalk (hsllD.weaken hR.structV.adhNext_le) (le_refl _)).symm
      have himg_shift : ∀ heSt ∈ St.hg.toHGraph.edges,
          ((St.hg.toHGraph.inc heSt).image (· + S.vNext)).image (fun lv => S'.vGlob.getD lv 0) =
          ((St.hg.toHGraph.inc heSt).image (fun lv => St.vGlob.getD lv 0)).image (fun lv => S.vGlob.getD lv 0) := by
        intro heSt hheSt
        rw [Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun lv hlv => ?_
        have hlv_lt := (hVt.arena_verts_lt heSt hheSt lv hlv).1
        dsimp only [Function.comp_def]; rw [Nat.add_comm lv S.vNext]; exact hR.vGlob_new lv hlv_lt
      rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
      · have hhSt : 2 * te ∈ St.nodeHalfEdges x.1.1 := (hdllSt.2.2.1 _).mpr
          ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩
        have haSt := hVt.arena_edge_of_half x.1 x.2 (2 * te) hhSt
        dsimp only
        rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.1, hsl_eq, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, himg_shift _ haSt.1]
        refine ⟨htn.2.2.2.2.2.2.2.2.2.1, rfl, ?_⟩
        rw [haSt.2.2, hv.2.2.2.2.2.2.2.1, hmapD, List.toFinset_reverse]
        ext g; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
        · rintro ⟨s, hs, rfl⟩; exact ⟨St.aVert.getD s 0, ⟨s, hs, rfl⟩, rfl⟩
      · have hhSt : 2 * te + 1 ∈ St.nodeHalfEdges x.1.1 := (hdllSt.2.2.1 _).mpr
          ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩
        have haSt := hVt.arena_edge_of_half x.1 x.2 (2 * te + 1) hhSt
        dsimp only
        rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.1, hsl_eq, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, himg_shift _ haSt.1]
        refine ⟨htn.2.2.2.2.2.2.2.2.2.2.1, rfl, ?_⟩
        rw [haSt.2.2, hv.2.2.2.2.2.2.2.2, hmapD, List.toFinset_reverse]
        ext g; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
        · rintro ⟨s, hs, rfl⟩; exact ⟨St.aVert.getD s 0, ⟨s, hs, rfl⟩, rfl⟩
    · -- Rewired leaf half-edge `hU = S.eToH[St.nLeafEdge[l]]`:
      -- `S'.hg.inc eNew = (St.hg.inc heV).image (+ S.vNext)`; its `S'.vGlob`-image equals
      -- `(St.hg.inc heV).image (S.vGlob ∘ St.vGlob)` = `(adh_{St}(l, x)).image S.vGlob` =
      -- `(inc_{torso(t)}(eU)).image S.vGlob` (by `torso_bd_singleton_eq_inc`!) = `adh_S(hU)`!
      have hrw := hR.rewired_leaf l hl hlf
      have hu := hleaf_to_hU l hl hlf
      have hlopp := leaf_opp_internal hVt hintEx hlf
      wr_set hV_st := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
      wr_set heV := St.hTorsoE.getD hV_st 0
      have hhV_mem : hV_st ∈ St.nodeHalfEdges x.1.1 := hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2
      have haSt := hVt.arena_edge_of_half x.1 x.2 hV_st hhV_mem
      have hactU := (hdll_t.2.2.1 _).mp hu.2.1
      have ho := hR.te_old _ hactU.1.1.2.1
      have hhe_te : S'.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 =
          S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 := by
        rcases hactU.1.2 with c | c
        · rw [c]; exact ho.2.2.2.2.2.1.trans (by rw [← c])
        · rw [c]; exact ho.2.2.2.2.2.2.trans (by rw [← c])
      have hsll_old := hV.adh_sll _ hactU.1.1
      have hadh_slots_eq : S'.teAdhSlots (S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) =
          S.teAdhSlots (S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) := by
        wr_set teU := S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0
        have hvalid : ValidSLL (S'.teAdhHead.getD teU 0) S'.aNext S'.adhNext (S.teAdhSlots teU) := by
          rw [ho.2.1]
          refine ⟨hsll_old.1.nodup, fun s hs => ⟨(hsll_old.1.bounds s hs).1, by rw [hR.adhNext_eq]; have := (hsll_old.1.bounds s hs).2; wr_omega⟩,
            hsll_old.1.head_eq, fun j hj => ?_, fun hne' => ?_⟩
          · rw [(hR.adh_old _ (hsll_old.1.bounds _ (List.getElem_mem (by wr_omega))).2).2]; exact hsll_old.1.step j hj
          · rw [(hR.adh_old _ (hsll_old.1.bounds _ (List.getLast_mem hne')).2).2]; exact hsll_old.1.last_zero hne'
        exact (validSLL_eq_slotWalk (hvalid.weaken hR.structV.adhNext_le) (le_refl _)).symm
      -- Key: `(St.hg.toHGraph.inc heV).image St.vGlob = S.hg.toHGraph.inc (St.nLeafEdge[l])`!
      have hinc_leaf : (St.hg.toHGraph.inc heV).image (fun lv => St.vGlob.getD lv 0) =
          S.hg.toHGraph.inc (St.nLeafEdge.getD l 0) := by
        rw [haSt.2.2]
        have hteV := ((hdllSt.2.2.1 hV_st).mp hhV_mem).1.1
        rw [hVAt.adh_eq _ hteV]
        -- The endpoints of `St.hEdge[hV_st]` are `l` (a leaf of `St` with `nLeafEdge = eU`) and `x`!
        have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
        have hld := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
        have hvV := hVt.te_valid _ hteV
        have hactV := (hdllSt.2.2.1 hV_st).mp hhV_mem
        have hepsV : (St.hNode.getD (2 * St.hEdge.getD hV_st 0) 0 = l ∧ St.hNode.getD (2 * St.hEdge.getD hV_st 0 + 1) 0 = x.1.1) ∨
            (St.hNode.getD (2 * St.hEdge.getD hV_st 0) 0 = x.1.1 ∧ St.hNode.getD (2 * St.hEdge.getD hV_st 0 + 1) 0 = l) := by
          rcases hactV.1.2 with c | c
          · right; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2,
              by rw [← hvV.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]⟩
          · left; exact ⟨by rw [← hvV.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1],
              (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2⟩
        -- Both directions give `adh_{St}(l, x) = (S.torsoHGraph t).bd {eU}`!
        have hadh_lx : (hVt.toSBD).adh ⟨St.hNode.getD (2 * St.hEdge.getD hV_st 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩
            ⟨St.hNode.getD (2 * St.hEdge.getD hV_st 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ =
            (S.torsoHGraph t).bd {St.nLeafEdge.getD l 0} := by
          have hne_lx : (⟨l, hl_cap, hlf.2.1⟩ : St.ActiveNode) ≠ x.1 := fun h => by
            have hval : l = x.1.1 := congrArg Subtype.val h; have := hlf.2.2; rw [hval] at this; wr_omega
          have hadj_lx : St.activeTree.Adj ⟨l, hl_cap, hlf.2.1⟩ x.1 := ⟨hne_lx, _, hteV, hepsV⟩
          have hsym : (hVt.toSBD).adh ⟨St.hNode.getD (2 * St.hEdge.getD hV_st 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩
              ⟨St.hNode.getD (2 * St.hEdge.getD hV_st 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ =
              (hVt.toSBD).adh ⟨l, hl_cap, hlf.2.1⟩ x.1 := by
            rcases hepsV with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · congr 1 <;> exact Subtype.ext (by assumption)
            · have h1' : (⟨St.hNode.getD (2 * St.hEdge.getD hV_st 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩ : St.ActiveNode) = x.1 := Subtype.ext h0
              have h2' : (⟨St.hNode.getD (2 * St.hEdge.getD hV_st 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ : St.ActiveNode) = ⟨l, hl_cap, hlf.2.1⟩ := Subtype.ext h1
              rw [h1', h2']; exact (hVt.toSBD).adh_symm (s := ⟨l, hl_cap, hlf.2.1⟩) (t := x.1) hadj_lx
          rw [hsym]; unfold SuperbranchDecomp.adh
          rw [SuperbranchDecomp.edgeSide_leaf (hVt.toSBD) hld hadj_lx]
          rfl
        rw [hadh_lx]
        -- Now apply `torso_bd_singleton_eq_inc`!
        ext lv; simp only [HGraph.mem_bd, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨e', rfl, _, hlv⟩, _⟩; rwa [SBDState.torsoHGraph_inc_of_mem hu.1] at hlv
        · intro hlv
          refine ⟨⟨_, rfl, hu.1, by rwa [SBDState.torsoHGraph_inc_of_mem hu.1]⟩, ?_⟩
          -- Map `lv` to `g = S.vGlob[lv] ∈ adh_S(t, u)` and apply `torso_bd_singleton_eq_inc` on `hVA.valid.toSBD`!
          have hhaT := hV.arena_edge_of_half tNode ht_deg _ hu.2.1
          have hg_adh : S.vGlob.getD lv 0 ∈ ((S.teAdhSlots (S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0)).map
              (fun a => S.aVert.getD a 0)).toFinset := by
            rw [← hhaT.2.2, hu.2.2]; exact Finset.mem_image_of_mem _ hlv
          rw [hVA.adh_eq _ hactU.1.1] at hg_adh
          -- Since `g ∈ adh_S(t, u)` and `t` is internal, `g ∈ (hV.toSBD.torso tNode).bd {u}` by `torso_bd_singleton_eq_inc`!
          wr_set uNbr : S.ActiveNode := (φ ⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩).1
          have huNbr_adj : S.activeTree.Adj tNode uNbr := (φ ⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩).2
          have hvS := hV.te_valid _ hactU.1.1
          have hg_tu : S.vGlob.getD lv 0 ∈ hV.toSBD.adh tNode uNbr := by
            have hop_u : S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0 = uNbr.1 :=
              (hphi_val ⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩).symm
            rcases hactU.1.2 with c | c
            · have h0 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0,
                  lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ : S.ActiveNode) = tNode :=
                Subtype.ext ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hactU.2)
              have h1 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 + 1) 0,
                  lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ : S.ActiveNode) = uNbr :=
                Subtype.ext (by dsimp only; rw [← hvS.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hop_u])
              rwa [h0, h1] at hg_adh
            · have h1 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 + 1) 0,
                  lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ : S.ActiveNode) = tNode :=
                Subtype.ext ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hactU.2)
              have h0 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0,
                  lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ : S.ActiveNode) = uNbr :=
                Subtype.ext (by dsimp only; rw [← hvS.2.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hop_u])
              rw [h0, h1] at hg_adh; exact (hV.toSBD.adh_symm (s := tNode) (t := uNbr) huNbr_adj) ▸ hg_adh
          have hbd := torso_bd_singleton_eq_inc hV.toSBD ht_deg huNbr_adj
          have hg_inc : S.vGlob.getD lv 0 ∈ (hV.toSBD.torso tNode).inc uNbr := by
            change S.vGlob.getD lv 0 ∈ hV.toSBD.adh uNbr tNode
            exact (hV.toSBD.adh_symm (s := uNbr) (t := tNode) huNbr_adj.symm) ▸ hg_tu
          rw [← hbd, HGraph.mem_bd] at hg_inc
          obtain ⟨u2, hu2_e, hu2_ne, hg_u2⟩ := hg_inc.2
          have hu2_ne' : u2 ≠ uNbr := fun h => hu2_ne (Finset.mem_singleton.mpr h)
          have hu2_adj : S.activeTree.Adj tNode u2 := (SimpleGraph.mem_neighborFinset ..).mp hu2_e
          have hg_adh2 : S.vGlob.getD lv 0 ∈ hV.toSBD.adh tNode u2 :=
            (hV.toSBD.adh_symm (s := tNode) (t := u2) hu2_adj) ▸ hg_u2
          -- Find the half-edge `h2 ∈ S.nodeHalfEdges t` going to `u2`; its `hTorsoE[h2] ≠ St.nLeafEdge[l]` contains `lv`!
          have hu2_adj' := hu2_adj
          obtain ⟨_, te2, hte2, hor2⟩ := hu2_adj'
          have hv2 := hV.te_valid te2 hte2
          have ⟨h2, hh2_mem, hh2_te, hh2_adh⟩ : ∃ h2 ∈ S.nodeHalfEdges t, S.hEdge.getD h2 0 = te2 ∧
              S.vGlob.getD lv 0 ∈ ((S.teAdhSlots te2).map (fun a => S.aVert.getD a 0)).toFinset := by
            rcases hor2 with ⟨a, b⟩ | ⟨a, b⟩
            · refine ⟨2 * te2, (hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.1.symm ▸ hte2,
                Or.inl (by rw [hv2.2.2.2.2.2.2.2.1])⟩, a⟩, hv2.2.2.2.2.2.2.2.1, ?_⟩
              rw [hVA.adh_eq te2 hte2]
              have h0 : (⟨S.hNode.getD (2 * te2) 0, lt_of_lt_of_le hv2.1 hV.nodeNext_le, hv2.2.1⟩ : S.ActiveNode) = tNode := Subtype.ext a
              have h1 : (⟨S.hNode.getD (2 * te2 + 1) 0, lt_of_lt_of_le hv2.2.2.1 hV.nodeNext_le, hv2.2.2.2.1⟩ : S.ActiveNode) = u2 := Subtype.ext b
              rw [h0, h1]; exact hg_adh2
            · refine ⟨2 * te2 + 1, (hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.2.symm ▸ hte2,
                Or.inr (by rw [hv2.2.2.2.2.2.2.2.2])⟩, b⟩, hv2.2.2.2.2.2.2.2.2, ?_⟩
              rw [hVA.adh_eq te2 hte2]
              have h0 : (⟨S.hNode.getD (2 * te2) 0, lt_of_lt_of_le hv2.1 hV.nodeNext_le, hv2.2.1⟩ : S.ActiveNode) = u2 := Subtype.ext a
              have h1 : (⟨S.hNode.getD (2 * te2 + 1) 0, lt_of_lt_of_le hv2.2.2.1 hV.nodeNext_le, hv2.2.2.2.1⟩ : S.ActiveNode) = tNode := Subtype.ext b
              rw [h0, h1]; exact (hV.toSBD.adh_symm (s := tNode) (t := u2) hu2_adj) ▸ hg_adh2
          have ha2 := hV.arena_edge_of_half tNode ht_deg h2 hh2_mem
          rw [← hh2_te, ← ha2.2.2] at hh2_adh
          obtain ⟨lv2, hlv2, hvg2⟩ := Finset.mem_image.mp hh2_adh
          have he2_in : S.hTorsoE.getD h2 0 ∈ S.torsoEdgeSet t :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨h2, hh2_mem, rfl⟩)
          have hlv_eq : lv2 = lv := hV.arena_vGlob_inj tNode ht_deg
            lv2 (HGraph.mem_edgeVerts.mpr ⟨_, he2_in, hlv2⟩)
            lv (HGraph.mem_edgeVerts.mpr ⟨_, hu.1, hlv⟩) hvg2
          subst hlv_eq
          have he2_ne : S.hTorsoE.getD h2 0 ≠ St.nLeafEdge.getD l 0 := by
            intro heq
            have hh2_eq : h2 = S.eToH.getD (St.nLeafEdge.getD l 0) 0 := by rw [← ha2.2.1, heq]
            have hop_u2 : S.hNode.getD (S.hOpp.getD h2 0) 0 = u2.1 := by
              rcases hor2 with ⟨a, b⟩ | ⟨a, b⟩
              · have h2eq : h2 = 2 * te2 := hdll_t.2.2.2 h2 hh2_mem (2 * te2)
                  ((hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.1.symm ▸ hte2, Or.inl (by rw [hv2.2.2.2.2.2.2.2.1])⟩, a⟩)
                  (by
                    have hact2 := (hdll_t.2.2.1 h2).mp hh2_mem
                    rcases hact2.1.2 with c | c
                    · rw [hh2_te] at c; rw [c]
                    · rw [hh2_te] at c; exact (hv2.2.2.2.2.1 (a.trans ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hact2.2).symm)).elim)
                rw [h2eq, hv2.2.2.2.2.2.1, b]
              · have h2eq : h2 = 2 * te2 + 1 := hdll_t.2.2.2 h2 hh2_mem (2 * te2 + 1)
                  ((hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.2.symm ▸ hte2, Or.inr (by rw [hv2.2.2.2.2.2.2.2.2])⟩, b⟩)
                  (by
                    have hact2 := (hdll_t.2.2.1 h2).mp hh2_mem
                    rcases hact2.1.2 with c | c
                    · rw [hh2_te] at c; exact (hv2.2.2.2.2.1 (((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hact2.2).trans b.symm)).elim
                    · rw [hh2_te] at c; rw [c])
                rw [h2eq, hv2.2.2.2.2.2.2.1, a]
            have : u2 = uNbr := Subtype.ext (hop_u2.symm.trans (by rw [hh2_eq]; exact (hphi_val ⟨⟨l, hl_cap, hlf.2.1⟩, hld⟩).symm))
            exact hu2_ne' this
          exact ⟨S.hTorsoE.getD h2 0, he2_in, he2_ne, by rwa [SBDState.torsoHGraph_inc_of_mem he2_in]⟩
      -- Now finish the image equality!
      dsimp only
      rw [hrw.2.2.1, hrw.2.2.2.1, hhe_te, hadh_slots_eq, hrw.2.1]
      refine ⟨hrw.1, rfl, ?_⟩
      have himg_shift : ((St.hg.toHGraph.inc heV).image (· + S.vNext)).image (fun lv => S'.vGlob.getD lv 0) =
          ((St.hg.toHGraph.inc heV).image (fun lv => St.vGlob.getD lv 0)).image (fun lv => S.vGlob.getD lv 0) := by
        rw [Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun lv hlv => ?_
        dsimp only [Function.comp_def]; rw [Nat.add_comm lv S.vNext]
        exact hR.vGlob_new lv (hVt.arena_verts_lt heV haSt.1 lv hlv).1
      rw [himg_shift, hinc_leaf]
      have hhaT := (hV.arena_edge_of_half tNode ht_deg _ hu.2.1).2.2
      rw [hu.2.2] at hhaT
      have h2 : (S.teAdhSlots (S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0)).map (fun a => S'.aVert.getD a 0) =
          (S.teAdhSlots (S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0)).map (fun a => S.aVert.getD a 0) :=
        List.map_congr_left fun a ha => (hR.adh_old a (hsll_old.1.bounds a ha).2).1
      rw [h2]; exact hhaT


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `arena_edges_cover` of
`S'.Valid G`. -/
theorem replacedValid_arena_edges_cover {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ he ∈ S'.hg.toHGraph.edges,
      ∃ (x : S'.ActiveNode), 2 ≤ S'.activeTree.degree x ∧
        S'.eToH.getD he 0 ∈ S'.nodeHalfEdges x.1 ∧ S'.hTorsoE.getD (S'.eToH.getD he 0) 0 = he := by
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
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.activeTree.degree (inr x) = St.activeTree.degree x.1 :=
    replacedValid_degree_inr hVA ht_cap ht_act ht_deg hVAt hR
  intro he hhe
  rcases hR.hg_edges_cover he hhe with ⟨heS, hnotL⟩ | ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, rfl⟩
  · obtain ⟨u, hudeg, hh_mem, hhe_eq⟩ := hV.arena_edges_cover he heS
    have hu_ne : u ≠ tNode := by
      intro hEq; subst hEq
      obtain ⟨l, hl, hlf, hle, _⟩ := hhU_to_leaf _ hh_mem
      exact hnotL l hl hlf (hle.trans hhe_eq)
    have hlt := hV.active_lt _ u.2.1 u.2.2
    have hne : u.1 ≠ t := fun h => hu_ne (Subtype.ext h)
    have hdllU := hV.node_dll u.1 u.2.1 u.2.2
    have hno_rew : ∀ h' ∈ S.nodeHalfEdges u.1,
        ∀ l < St.nodeNext, isLeafNode St l → S.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h' := by
      intro h' hh' l hl hlf heq
      have hht := (hleaf_to_hU l hl hlf).2.1; rw [heq] at hht
      exact hne (((hdllU.2.2.1 h').mp hh').2.symm.trans ((hdll_t.2.2.1 h').mp hht).2)
    have hhe_slots : S'.nodeHalfEdges u.1 = S.nodeHalfEdges u.1 := by
      have hvalid : ValidDLL (S'.nEdgeHead.getD u.1 0) S'.hPrev S'.hNext (2 * S'.teNext) (S.nodeHalfEdges u.1) := by
        rw [(hR.node_old u.1 hlt hne).2.2.2.2.2.2]
        refine validDLL_of_eq (validDLL_weaken_bound hdllU.1 (by rw [hR.teNext_eq]; wr_omega)) fun s hs => ?_
        have hp := hR.old_half_pres s (hdllU.1.bounds s hs).2 (hno_rew s hs)
        exact ⟨hp.2.2.1, hp.2.2.2⟩
      exact (validSLL_eq_slotWalk (hvalid.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    have hhg := hR.old_hg_pres he heS hnotL
    have hp := hR.old_half_pres _ (hdllU.1.bounds _ hh_mem).2 (hno_rew _ hh_mem)
    refine ⟨inl ⟨u, hu_ne⟩, by rw [hdeg_inl]; exact hudeg, ?_, ?_⟩
    · dsimp only [inl]; rw [hhe_slots, hhg.2.2]; exact hh_mem
    · rw [hhg.2.2, hp.2.1]; exact hhe_eq
  · have htn := hR.te_new te hte hint
    have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
    rcases hdir with rfl | rfl
    · wr_set x0 : St.ActiveNode := ⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩
      have hx0_deg : 2 ≤ St.activeTree.degree x0 := hVt.deg_ge2_of_isLeaf_zero x0 hint.2.2.2.1
      obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x0.1 hv.1 hv.2.1 hint.2.2.2.1
      have hhe_slots : S'.nodeHalfEdges (inr ⟨x0, hx0_deg⟩).1 = slots :=
        (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
      refine ⟨inr ⟨x0, hx0_deg⟩, by rw [hdeg_inr]; exact hx0_deg, ?_, ?_⟩
      · rw [hhe_slots, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hiffX]; left; exact ⟨te, hte, hint, Or.inl ⟨rfl, rfl⟩⟩
      · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.1]
    · wr_set x1 : St.ActiveNode := ⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩
      have hx1_deg : 2 ≤ St.activeTree.degree x1 := hVt.deg_ge2_of_isLeaf_zero x1 hint.2.2.2.2
      obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x1.1 hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2
      have hhe_slots : S'.nodeHalfEdges (inr ⟨x1, hx1_deg⟩).1 = slots :=
        (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
      refine ⟨inr ⟨x1, hx1_deg⟩, by rw [hdeg_inr]; exact hx1_deg, ?_, ?_⟩
      · rw [hhe_slots, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hiffX]; left; exact ⟨te, hte, hint, Or.inr ⟨rfl, rfl⟩⟩
      · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · have hrw := hR.rewired_leaf l hl hlf
    have hlopp := leaf_opp_internal hVt hintEx hlf
    wr_set v : St.ActiveNode := ⟨St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0,
      lt_of_lt_of_le hlopp.2.2.2.2.2.2.2.2.1 hVt.nodeNext_le, hlopp.2.2.2.2.2.2.2.2.2.1⟩
    have hv_deg : 2 ≤ St.activeTree.degree v := hVt.deg_ge2_of_isLeaf_zero v hlopp.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨slots, hdllV, hiffV⟩ := hR.new_dll v.1 hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
    have hhe_slots : S'.nodeHalfEdges (inr ⟨v, hv_deg⟩).1 = slots :=
      (validSLL_eq_slotWalk (hdllV.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    refine ⟨inr ⟨v, hv_deg⟩, by rw [hdeg_inr]; exact hv_deg, ?_, ?_⟩
    · rw [hhe_slots, hrw.2.2.2.1, hiffV]; right; exact ⟨l, hl, hlf, rfl, rfl⟩
    · rw [hrw.2.2.2.1, hrw.2.2.1]


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `arena_verts_lt` of `S'.Valid
G`. -/
theorem replacedValid_arena_verts_lt {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ he ∈ S'.hg.toHGraph.edges, ∀ lv ∈ S'.hg.toHGraph.inc he,
      lv < S'.vNext ∧ S'.vGlob.getD lv 0 < S'.capVG := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  let tNode : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  intro he hhe lv hlv
  have hvg_lt : ∀ w ∈ (S.torsoHGraph t).verts, S.vGlob.getD w 0 < S'.capVG := fun w hw => by
    rw [SBDState.torsoHGraph_verts] at hw
    obtain ⟨e, he_t, hwe⟩ := HGraph.mem_edgeVerts.mp hw
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he_t)
    rw [hR.caps.2.2.2.1]; exact (hV.arena_verts_lt _ (hV.arena_edge_of_half tNode ht_deg h hh).1 w hwe).2
  rcases hR.hg_edges_cover he hhe with ⟨heS, hnotL⟩ | ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, rfl⟩
  · have hhg := hR.old_hg_pres he heS hnotL
    rw [hhg.2.1] at hlv
    have hlt := hV.arena_verts_lt he heS lv hlv
    exact ⟨by rw [hR.vNext_eq]; wr_omega, by rw [hR.vGlob_old lv hlt.1, hR.caps.2.2.2.1]; exact hlt.2⟩
  · have htn := hR.te_new te hte hint
    have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
    have check_heSt : ∀ heSt ∈ St.hg.toHGraph.edges,
        lv ∈ (St.hg.toHGraph.inc heSt).image (· + S.vNext) → lv < S'.vNext ∧ S'.vGlob.getD lv 0 < S'.capVG := by
      intro heSt hheSt hmem
      obtain ⟨lv0, hlv0, rfl⟩ := Finset.mem_image.mp hmem
      have hlt0 := (hVt.arena_verts_lt heSt hheSt lv0 hlv0).1
      refine ⟨by rw [hR.vNext_eq]; wr_omega, ?_⟩
      rw [Nat.add_comm lv0 S.vNext, hR.vGlob_new lv0 hlt0]
      -- `St.vGlob[lv0] ∈ (S.torsoHGraph t).verts` via `St.arena_edges_cover` + `St.arena_edge_of_half` + `hVAt.adh_eq`!
      obtain ⟨y, hydeg, hhy, hhe_y⟩ := hVt.arena_edges_cover heSt hheSt
      have haY := hVt.arena_edge_of_half y hydeg _ hhy
      rw [hhe_y] at haY
      have hg_in : St.vGlob.getD lv0 0 ∈ ((St.teAdhSlots (St.hEdge.getD (St.eToH.getD heSt 0) 0)).map
          (fun a => St.aVert.getD a 0)).toFinset := by
        rw [← haY.2.2]; exact Finset.mem_image_of_mem _ hlv0
      have hteY := (((hVt.node_dll y.1 y.2.1 y.2.2).2.2.1 _).mp hhy).1.1
      rw [hVAt.adh_eq _ hteY] at hg_in
      exact hvg_lt _ (SuperbranchDecomp.adh_subset_verts hVt.toSBD _ _ hg_in)
    rcases hdir with rfl | rfl
    · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hlv
      have hdll0 := hVt.node_dll _ (lt_of_lt_of_le hv.1 hVt.nodeNext_le) hv.2.1
      have hh0 : 2 * te ∈ St.nodeHalfEdges (St.hNode.getD (2 * te) 0) := (hdll0.2.2.1 _).mpr
        ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, rfl⟩
      exact check_heSt _ (hVt.arena_edge_of_half ⟨_, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩
        (hVt.deg_ge2_of_isLeaf_zero _ hint.2.2.2.1) _ hh0).1 hlv
    · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hlv
      have hdll1 := hVt.node_dll _ (lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le) hv.2.2.2.1
      have hh1 : 2 * te + 1 ∈ St.nodeHalfEdges (St.hNode.getD (2 * te + 1) 0) := (hdll1.2.2.1 _).mpr
        ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, rfl⟩
      exact check_heSt _ (hVt.arena_edge_of_half ⟨_, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩
        (hVt.deg_ge2_of_isLeaf_zero _ hint.2.2.2.2) _ hh1).1 hlv
  · have hrw := hR.rewired_leaf l hl hlf
    have hlopp := leaf_opp_internal hVt hintEx hlf
    rw [hrw.2.1] at hlv
    obtain ⟨lv0, hlv0, rfl⟩ := Finset.mem_image.mp hlv
    have hlt0 := (hVt.arena_verts_lt _ hlopp.2.2.2.2.2.2.2.2.2.2.2.1 lv0 hlv0).1
    refine ⟨by rw [hR.vNext_eq]; wr_omega, ?_⟩
    rw [Nat.add_comm lv0 S.vNext, hR.vGlob_new lv0 hlt0]
    obtain ⟨y, hydeg, hhy, hhe_y⟩ := hVt.arena_edges_cover _ hlopp.2.2.2.2.2.2.2.2.2.2.2.1
    have haY := hVt.arena_edge_of_half y hydeg _ hhy; rw [hhe_y] at haY
    have hg_in := haY.2.2 ▸ Finset.mem_image_of_mem (fun lv => St.vGlob.getD lv 0) hlv0
    have hteY := (((hVt.node_dll y.1 y.2.1 y.2.2).2.2.1 _).mp hhy).1.1
    rw [hVAt.adh_eq _ hteY] at hg_in
    exact hvg_lt _ (SuperbranchDecomp.adh_subset_verts hVt.toSBD _ _ hg_in)


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `arena_verts_disj` of
`S'.Valid G`. -/
theorem replacedValid_arena_verts_disj {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x y : S'.ActiveNode, x ≠ y →
      2 ≤ S'.activeTree.degree x → 2 ≤ S'.activeTree.degree y →
      Disjoint (S'.torsoVertSet x.1) (S'.torsoVertSet y.1) := by
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  -- Helper: for `inl u` (`2 ≤ deg u`), `S'.torsoVertSet (inl u) = S.torsoVertSet u ⊆ [0, S.vNext)`;
  -- for `inr x`, `S'.torsoVertSet (inr x) = (St.torsoVertSet x).image (· + S.vNext) ⊆ [S.vNext, S'.vNext)`!
  have htv_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, 2 ≤ S.activeTree.degree u.1 →
      S'.torsoVertSet (inl u).1 = S.torsoVertSet u.1.1 := by
    intro u hudeg
    have heq := isReplacedState_other_torsoHGraph_eq hV ht_cap ht_act ht_deg hVt hR
      u.1.2.1 u.1.2.2 (fun h => u.2 (Subtype.ext h)) hudeg
    rw [← SBDState.torsoHGraph_verts, ← SBDState.torsoHGraph_verts, heq]
  have htv_inr : ∀ x : {x : St.ActiveNode // 2 ≤ St.activeTree.degree x},
      S'.torsoVertSet (inr x).1 = (St.torsoVertSet x.1.1).image (· + S.vNext) := by
    intro x
    have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
    have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x.1.1 hltX x.1.2.2 hlX
    have hhe_eq : S'.nodeHalfEdges (inr x).1 = slots :=
      (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    have hdllSt := hVt.node_dll x.1.1 x.1.2.1 x.1.2.2
    ext lv
    simp only [SBDState.torsoVertSet, HGraph.mem_edgeVerts, SBDState.torsoEdgeSet,
      List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, hlv⟩
      rw [hhe_eq] at hh
      rcases (hiffX h).mp hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩
      · have htn := hR.te_new te hte hint
        have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
        rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
        · rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hlv
          obtain ⟨lv0, hlv0, rfl⟩ := Finset.mem_image.mp hlv
          have hhSt : 2 * te ∈ St.nodeHalfEdges x.1.1 := (hdllSt.2.2.1 _).mpr
            ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩
          exact ⟨lv0, ⟨_, ⟨2 * te, hhSt, rfl⟩, hlv0⟩, rfl⟩
        · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hlv
          obtain ⟨lv0, hlv0, rfl⟩ := Finset.mem_image.mp hlv
          have hhSt : 2 * te + 1 ∈ St.nodeHalfEdges x.1.1 := (hdllSt.2.2.1 _).mpr
            ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩
          exact ⟨lv0, ⟨_, ⟨2 * te + 1, hhSt, rfl⟩, hlv0⟩, rfl⟩
      · have hrw := hR.rewired_leaf l hl hlf
        have hlopp := leaf_opp_internal hVt hintEx hlf
        rw [hrw.2.2.1, hrw.2.1] at hlv
        obtain ⟨lv0, hlv0, rfl⟩ := Finset.mem_image.mp hlv
        exact ⟨lv0, ⟨_, ⟨_, hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2, rfl⟩, hlv0⟩, rfl⟩
    · rintro ⟨lv0, ⟨_, ⟨hSt, hhSt, rfl⟩, hlv0⟩, rfl⟩
      have hact := (hdllSt.2.2.1 hSt).mp hhSt
      have hv := hVt.te_valid _ hact.1.1
      by_cases hint : isIntTE St (St.hEdge.getD hSt 0)
      · have htn := hR.te_new _ hact.1.1.2.1 hint
        rcases hact.1.2 with c | c
        · have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 :=
            (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
          have hm : 2 * (S.teNext + countIntEdges St (St.hEdge.getD hSt 0)) ∈ S'.nodeHalfEdges (inr x).1 := by
            rw [hhe_eq, hiffX]; left; exact ⟨_, hact.1.1.2.1, hint, Or.inl ⟨hx0, rfl⟩⟩
          refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
          rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← c]
          exact Finset.mem_image_of_mem _ hlv0
        · have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1 :=
            (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
          have hm : 2 * (S.teNext + countIntEdges St (St.hEdge.getD hSt 0)) + 1 ∈ S'.nodeHalfEdges (inr x).1 := by
            rw [hhe_eq, hiffX]; left; exact ⟨_, hact.1.1.2.1, hint, Or.inr ⟨hx1, rfl⟩⟩
          refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
          rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← c]
          exact Finset.mem_image_of_mem _ hlv0
      · -- Non-internal edge at `x`: opposite endpoint `l` is a leaf!
        wr_set l := St.hNode.getD (St.hOpp.getD hSt 0) 0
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
        refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
        rw [hrw.2.2.1, hrw.2.1, hopp_eq, hopp_opp]
        exact Finset.mem_image_of_mem _ hlv0
  intro z₁ z₂ hne hz₁ hz₂
  rcases hRepG.cover z₁ with ⟨u₁, rfl⟩ | ⟨x₁, rfl⟩ <;> rcases hRepG.cover z₂ with ⟨u₂, rfl⟩ | ⟨x₂, rfl⟩
  · rw [hdeg_inl u₁] at hz₁; rw [hdeg_inl u₂] at hz₂
    rw [htv_inl u₁ hz₁, htv_inl u₂ hz₂]
    exact hV.arena_verts_disj u₁.1 u₂.1 (fun h => hne (congrArg inl (Subtype.ext h))) hz₁ hz₂
  · rw [hdeg_inl u₁] at hz₁; rw [htv_inl u₁ hz₁, htv_inr x₂]
    rw [Finset.disjoint_left]
    intro lv hlv1 hlv2
    obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hlv1
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hlt := (hV.arena_verts_lt _ (hV.arena_edge_of_half u₁.1 hz₁ h hh).1 lv hve).1
    obtain ⟨lv0, _, rfl⟩ := Finset.mem_image.mp hlv2; wr_omega
  · rw [hdeg_inl u₂] at hz₂; rw [htv_inr x₁, htv_inl u₂ hz₂]
    rw [Finset.disjoint_left]
    intro lv hlv1 hlv2
    obtain ⟨lv0, _, rfl⟩ := Finset.mem_image.mp hlv1
    obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hlv2
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hlt := (hV.arena_verts_lt _ (hV.arena_edge_of_half u₂.1 hz₂ h hh).1 _ hve).1; wr_omega
  · rw [htv_inr x₁, htv_inr x₂, Finset.disjoint_left]
    intro lv hlv1 hlv2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hlv1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hlv2
    have hba : b = a := by wr_omega
    subst hba
    exact Finset.disjoint_left.mp (hVt.arena_verts_disj x₁.1 x₂.1 (fun h => hne (congrArg inr (Subtype.ext h))) x₁.2 x₂.2) ha hb


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `arena_vGlob_inj` of
`S'.Valid G`. -/
theorem replacedValid_arena_vGlob_inj {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode, 2 ≤ S'.activeTree.degree x →
      ∀ lv₁ ∈ S'.torsoVertSet x.1, ∀ lv₂ ∈ S'.torsoVertSet x.1,
        S'.vGlob.getD lv₁ 0 = S'.vGlob.getD lv₂ 0 → lv₁ = lv₂ := by
  have hV := hVA.valid
  have hVt := hVAt.valid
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
  intro z hz lv₁ hlv₁ lv₂ hlv₂ heq
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · rw [hdeg_inl u] at hz
    have heqG := isReplacedState_other_torsoHGraph_eq hV ht_cap ht_act ht_deg hVt hR
      u.1.2.1 u.1.2.2 (fun h => u.2 (Subtype.ext h)) hz
    have htv : S'.torsoVertSet (inl u).1 = S.torsoVertSet u.1.1 := by
      rw [← SBDState.torsoHGraph_verts, ← SBDState.torsoHGraph_verts, heqG]
    rw [htv] at hlv₁ hlv₂
    have hlt_v : ∀ lv ∈ S.torsoVertSet u.1.1, lv < S.vNext := fun lv hlv => by
      obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hlv
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact (hV.arena_verts_lt _ (hV.arena_edge_of_half u.1 hz h hh).1 lv hve).1
    rw [hR.vGlob_old lv₁ (hlt_v lv₁ hlv₁), hR.vGlob_old lv₂ (hlt_v lv₂ hlv₂)] at heq
    exact hV.arena_vGlob_inj u.1 hz lv₁ hlv₁ lv₂ hlv₂ heq
  · -- `S'.torsoVertSet (inr x) = (St.torsoVertSet x).image (· + S.vNext)`, and `S.vGlob ∘ St.vGlob` is injective!
    have htv_sub : ∀ lv ∈ S'.torsoVertSet (inr x).1,
        ∃ lv0 ∈ St.torsoVertSet x.1.1, lv = lv0 + S.vNext ∧ lv0 < St.vNext ∧ St.vGlob.getD lv0 0 ∈ S.torsoVertSet t := by
      intro lv hlv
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
          ∃ lv0 ∈ St.torsoVertSet x.1.1, lv = lv0 + S.vNext ∧ lv0 < St.vNext ∧ St.vGlob.getD lv0 0 ∈ S.torsoVertSet t := by
        intro hSt hhSt hmem
        obtain ⟨lv0, hlv0, rfl⟩ := Finset.mem_image.mp hmem
        have haSt := hVt.arena_edge_of_half x.1 x.2 hSt hhSt
        have hlt0 := (hVt.arena_verts_lt _ haSt.1 lv0 hlv0).1
        have hg_in : St.vGlob.getD lv0 0 ∈ ((St.teAdhSlots (St.hEdge.getD hSt 0)).map (fun a => St.aVert.getD a 0)).toFinset := by
          rw [← haSt.2.2]; exact Finset.mem_image_of_mem _ hlv0
        have hteSt := ((hdllSt.2.2.1 hSt).mp hhSt).1.1
        rw [hVAt.adh_eq _ hteSt] at hg_in
        have hmem_t : St.vGlob.getD lv0 0 ∈ S.torsoVertSet t := by
          rw [← SBDState.torsoHGraph_verts]; exact SuperbranchDecomp.adh_subset_verts hVt.toSBD _ _ hg_in
        exact ⟨lv0, HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hSt, hhSt, rfl⟩), hlv0⟩, rfl, hlt0, hmem_t⟩
      rcases (hiffX h).mp hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩
      · have htn := hR.te_new te hte hint
        have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
        rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
        · rw [htn.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hve
          exact finish (2 * te) ((hdllSt.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩,
            Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩) hve
        · rw [htn.2.2.2.2.2.2.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hve
          exact finish (2 * te + 1) ((hdllSt.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩,
            Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩) hve
      · have hrw := hR.rewired_leaf l hl hlf
        have hlopp := leaf_opp_internal hVt hintEx hlf
        rw [hrw.2.2.1, hrw.2.1] at hve
        exact finish _ (hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2) hve
    obtain ⟨a, ha_tv, rfl, ha_lt, ha_t⟩ := htv_sub lv₁ hlv₁
    obtain ⟨b, hb_tv, rfl, hb_lt, hb_t⟩ := htv_sub lv₂ hlv₂
    rw [Nat.add_comm a S.vNext, Nat.add_comm b S.vNext, hR.vGlob_new a ha_lt, hR.vGlob_new b hb_lt] at heq
    have hvg_eq := hV.arena_vGlob_inj tNode ht_deg _ ha_t _ hb_t heq
    have hab := hVt.arena_vGlob_inj x.1 x.2 a ha_tv b hb_tv hvg_eq
    rw [hab]


set_option maxHeartbeats 800000 in
/-- A step of `isReplacedState_valid` (Korhonen, Lemma 8.5): the field `node_size_eq` of `S'.Valid
G`. -/
theorem replacedValid_node_size_eq {G : HGraph ℕ ℕ} {S St S' : SBDState} {t : ℕ} {nodeMap : List ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap) :
    ∀ x : S'.ActiveNode, 2 ≤ S'.activeTree.degree x →
      S'.nSize.getD x.1 0 =
        S'.nDeg.getD x.1 0 +
          ((S'.nodeHalfEdges x.1).map (fun h => S'.teAdhLen.getD (S'.hEdge.getD h 0) 0)).sum := by
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hleaf_to_hU : ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU :=
    replacedValid_leaf_to_half hVA ht_cap ht_act ht_deg hVAt hR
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
  have hphi_val : ∀ ℓ, (φ_to ℓ).1.1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD ℓ.1.1 0) 0) 0) 0 :=
    fun ℓ => (hphi_fwd ℓ).choose_spec.2
  have hphi_bij : Function.Bijective φ_to :=
    replacedValid_phi_bij hVA ht_cap ht_act ht_deg hVAt hR
  let φ : {ℓ : St.ActiveNode // St.activeTree.degree ℓ ≤ 1} ≃ {u : S.ActiveNode // S.activeTree.Adj tNode u} :=
    Equiv.ofBijective φ_to hphi_bij
  have hRepG : IsReplacedGraph S.activeTree St.activeTree S'.activeTree tNode inl inr φ :=
    replacedValid_isReplacedGraph hVA ht_cap ht_act ht_deg hVAt hR
  have hdeg_inl : ∀ u : {u : S.ActiveNode // u ≠ tNode}, S'.activeTree.degree (inl u) = S.activeTree.degree u.1 :=
    replacedValid_degree_inl hVA ht_cap ht_act ht_deg hVAt hR
  intro z hz
  rcases hRepG.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · rw [hdeg_inl u] at hz
    have hlt := hV.active_lt _ u.1.2.1 u.1.2.2
    have hne : u.1.1 ≠ t := fun h => u.2 (Subtype.ext h)
    have hdllU := hV.node_dll u.1.1 u.1.2.1 u.1.2.2
    have hno_rew : ∀ h' ∈ S.nodeHalfEdges u.1.1,
        ∀ l < St.nodeNext, isLeafNode St l → S.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h' := by
      intro h' hh' l hl hlf heq
      have hht := (hleaf_to_hU l hl hlf).2.1; rw [heq] at hht
      exact hne (((hdllU.2.2.1 h').mp hh').2.symm.trans ((hdll_t.2.2.1 h').mp hht).2)
    have hhe_eq : S'.nodeHalfEdges u.1.1 = S.nodeHalfEdges u.1.1 := by
      have hvalid : ValidDLL (S'.nEdgeHead.getD u.1.1 0) S'.hPrev S'.hNext (2 * S'.teNext) (S.nodeHalfEdges u.1.1) := by
        rw [(hR.node_old u.1.1 hlt hne).2.2.2.2.2.2]
        refine validDLL_of_eq (validDLL_weaken_bound hdllU.1 (by rw [hR.teNext_eq]; wr_omega)) fun s hs => ?_
        have hp := hR.old_half_pres s (hdllU.1.bounds s hs).2 (hno_rew s hs)
        exact ⟨hp.2.2.1, hp.2.2.2⟩
      exact (validSLL_eq_slotWalk (hvalid.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    dsimp only [inl]
    rw [(hR.node_old u.1.1 hlt hne).2.2.2.2.1, (hR.node_old u.1.1 hlt hne).2.2.2.1, hhe_eq, hV.node_size_eq u.1 hz]
    congr 1; congr 1
    refine List.map_congr_left fun h hh => ?_
    have hact := (hdllU.2.2.1 h).mp hh
    have ho := hR.te_old _ hact.1.1.2.1
    have hhe_te : S'.hEdge.getD h 0 = S.hEdge.getD h 0 := by
      rcases hact.1.2 with c | c
      · rw [c]; exact ho.2.2.2.2.2.1.trans (by rw [← c])
      · rw [c]; exact ho.2.2.2.2.2.2.trans (by rw [← c])
    rw [hhe_te, ho.2.2.1]
  · -- For `inr x`, `S'.nSize = St.nSize = St.nDeg + ∑_{hSt ∈ St.nodeHalfEdges x} St.teAdhLen[St.hEdge[hSt]]`,
    -- and `S'.teAdhLen` matches `St.teAdhLen` on every half-edge via the bijection `St.nodeHalfEdges x ≃ S'.nodeHalfEdges (inr x)`!
    have hltX := hVt.active_lt _ x.1.2.1 x.1.2.2
    have hlX : St.nIsLeaf.getD x.1.1 0 = 0 := by
      have h01 := (hVt.leaf_flag x.1).2; have hne1 : St.nIsLeaf.getD x.1.1 0 ≠ 1 := fun h => by
        have := (hVt.leaf_flag x.1).1.mp h; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hnm := hR.node_new _ hltX x.1.2.2 hlX
    dsimp only [inr]
    rw [hnm.1, hnm.2.2.2.2, hnm.2.2.2.1, hVt.node_size_eq x.1 x.2]
    congr 1
    -- Both lists are `Nodup` and each half-edge `h` has `teAdhLen = |inc(hTorsoE[h])|`!
    have hdllX' := hnode_dll' (inr x).1 (inr x).2.1 (inr x).2.2
    have hdllSt := hVt.node_dll x.1.1 x.1.2.1 x.1.2.2
    obtain ⟨slots, hdllX, hiffX⟩ := hR.new_dll x.1.1 hltX x.1.2.2 hlX
    have hhe_eq : S'.nodeHalfEdges (inr x).1 = slots :=
      (validSLL_eq_slotWalk (hdllX.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega)) (le_refl _)).symm
    -- Sum over `St.nodeHalfEdges x.1.1` = sum over `S'.nodeHalfEdges (inr x).1` via the bijection `f`!
    let f : ℕ → ℕ := fun hSt =>
      let te := St.hEdge.getD hSt 0
      if isIntTE St te then
        if hSt = 2 * te then 2 * (S.teNext + countIntEdges St te)
        else 2 * (S.teNext + countIntEdges St te) + 1
      else
        S.eToH.getD (St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD hSt 0) 0) 0) 0
    -- Show `f` is a bijection preserving `teAdhLen[hEdge[·]]`:
    -- For internal edges: `S'.teAdhLen[te'] = St.teAdhLen[te]` by `hR.te_new`.
    -- For leaf edges: `St.teAdhLen[te_l] = |inc_St(heV)| = |inc_S(eU)| = S.teAdhLen[te_u] = S'.teAdhLen[te_u]`!
    rw [← hnm.1, ← List.sum_toFinset _ hdllSt.1.nodup, ← List.sum_toFinset _ hdllX'.1.nodup]
    have hf_len : ∀ hSt ∈ St.nodeHalfEdges x.1.1,
        f hSt ∈ S'.nodeHalfEdges (inr x).1 ∧
        S'.teAdhLen.getD (S'.hEdge.getD (f hSt) 0) 0 = St.teAdhLen.getD (St.hEdge.getD hSt 0) 0 := by
      intro hSt hhSt
      have hact := (hdllSt.2.2.1 hSt).mp hhSt
      have hv := hVt.te_valid _ hact.1.1
      by_cases hint : isIntTE St (St.hEdge.getD hSt 0)
      · have htn := hR.te_new _ hact.1.1.2.1 hint
        dsimp only [f]; rw [ite_eq_left hint]
        rcases hact.1.2 with c | c
        · rw [ite_eq_left c]
          have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
          refine ⟨by rw [hhe_eq, hiffX]; left; exact ⟨_, hact.1.1.2.1, hint, Or.inl ⟨hx0, rfl⟩⟩, ?_⟩
          rw [htn.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.1]
        · have hne : hSt ≠ 2 * St.hEdge.getD hSt 0 := by wr_omega
          rw [ite_eq_right hne]
          have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
          refine ⟨by rw [hhe_eq, hiffX]; left; exact ⟨_, hact.1.1.2.1, hint, Or.inr ⟨hx1, rfl⟩⟩, ?_⟩
          rw [htn.2.2.2.2.2.2.1, htn.2.2.2.2.2.2.2.1]
      · dsimp only [f]; rw [ite_eq_right hint]
        wr_set l := St.hNode.getD (St.hOpp.getD hSt 0) 0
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
        have hm : S.eToH.getD (St.nLeafEdge.getD l 0) 0 ∈ S'.nodeHalfEdges (inr x).1 := by
          rw [hhe_eq, hiffX]; right; exact ⟨l, hl_info.1, hl_info, by rw [hopp_eq, hopp_opp, hact.2], rfl⟩
        refine ⟨hm, ?_⟩
        -- Equal lengths: both equal `(S.hg.toHGraph.inc (St.nLeafEdge[l])).card`!
        have hu := hleaf_to_hU l hl_info.1 hl_info
        have hactU := (hdll_t.2.2.1 _).mp hu.2.1
        have ho := hR.te_old _ hactU.1.1.2.1
        have hhe_te : S'.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 =
            S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 := by
          rcases hactU.1.2 with c | c
          · rw [c]; exact ho.2.2.2.2.2.1.trans (by rw [← c])
          · rw [c]; exact ho.2.2.2.2.2.2.trans (by rw [← c])
        rw [hhe_te, ho.2.2.1]
        have hlenS := hV.card_inc_eq_adhLen ht_deg hu.2.1
        have hlenSt := hVt.card_inc_eq_adhLen x.2 hhSt
        -- Show `(St.hg.inc (St.hTorsoE[hSt])).card = (S.hg.inc (S.hTorsoE[hU])).card` using `St.vGlob` injectivity
        -- and `S.torsoHGraph t`'s singleton border = `inc`!
        have hrw := hR.rewired_leaf l hl_info.1 hl_info
        have haSt := hVt.arena_edge_of_half x.1 x.2 hSt hhSt
        have haS := hV.arena_edge_of_half tNode ht_deg _ hu.2.1
        have hinjS : Set.InjOn (fun lv => S.vGlob.getD lv 0) (S.hg.toHGraph.inc (S.hTorsoE.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0)) := by
          intro a ha b hb hab
          exact hV.arena_vGlob_inj tNode ht_deg a (HGraph.mem_edgeVerts.mpr ⟨_, hu.2.2.symm ▸ hu.1, ha⟩)
            b (HGraph.mem_edgeVerts.mpr ⟨_, hu.2.2.symm ▸ hu.1, hb⟩) hab
        have hinjSt : Set.InjOn (fun lv => St.vGlob.getD lv 0) (St.hg.toHGraph.inc (St.hTorsoE.getD hSt 0)) := by
          intro a ha b hb hab
          exact hVt.arena_vGlob_inj x.1 x.2 a
            (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hSt, hhSt, rfl⟩), ha⟩)
            b (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hSt, hhSt, rfl⟩), hb⟩) hab
        have hhs_eq : (St.hg.toHGraph.inc (St.hTorsoE.getD hSt 0)).image (fun lv => St.vGlob.getD lv 0) =
            S.hg.toHGraph.inc (S.hTorsoE.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) := by
          rw [haSt.2.2, hVAt.adh_eq _ hact.1.1, hu.2.2]
          have hl_cap : l < St.capN := lt_of_lt_of_le hl_info.1 hVt.nodeNext_le
          have hld := (hVt.leaf_flag ⟨l, hl_cap, hl_info.2.1⟩).1.mp hl_info.2.2
          have hne_lx : (⟨l, hl_cap, hl_info.2.1⟩ : St.ActiveNode) ≠ x.1 := fun h => by
            have hval : l = x.1.1 := congrArg Subtype.val h; have := hl_info.2.2; rw [hval] at this; wr_omega
          have hepsV : (St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = l ∧ St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x.1.1) ∨
              (St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x.1.1 ∧ St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = l) := by
            rcases hact.1.2 with c | c
            · right; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2,
                by dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]⟩
            · left; exact ⟨by dsimp only [l]; rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1],
                (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2⟩
          have hadj_lx : St.activeTree.Adj ⟨l, hl_cap, hl_info.2.1⟩ x.1 := ⟨hne_lx, _, hact.1.1, hepsV⟩
          have hsym : (hVt.toSBD).adh ⟨St.hNode.getD (2 * St.hEdge.getD hSt 0) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩
              ⟨St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩ =
              (hVt.toSBD).adh ⟨l, hl_cap, hl_info.2.1⟩ x.1 := by
            rcases hepsV with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · congr 1 <;> exact Subtype.ext (by assumption)
            · have h1' : (⟨St.hNode.getD (2 * St.hEdge.getD hSt 0) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩ : St.ActiveNode) = x.1 := Subtype.ext h0
              have h2' : (⟨St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩ : St.ActiveNode) = ⟨l, hl_cap, hl_info.2.1⟩ := Subtype.ext h1
              rw [h1', h2']; exact (hVt.toSBD).adh_symm (s := ⟨l, hl_cap, hl_info.2.1⟩) (t := x.1) hadj_lx
          rw [hsym]; unfold SuperbranchDecomp.adh
          rw [SuperbranchDecomp.edgeSide_leaf (hVt.toSBD) hld hadj_lx]
          change (S.torsoHGraph t).bd {St.nLeafEdge.getD l 0} = _
          -- Same singleton border = inc identity on `S.torsoHGraph t`!
          ext lv; simp only [HGraph.mem_bd, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, rfl, _, hlv⟩, _⟩; rwa [SBDState.torsoHGraph_inc_of_mem hu.1] at hlv
          · intro hlv
            refine ⟨⟨_, rfl, hu.1, by rwa [SBDState.torsoHGraph_inc_of_mem hu.1]⟩, ?_⟩
            have hg_adh : S.vGlob.getD lv 0 ∈ ((S.teAdhSlots (S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0)).map
                (fun a => S.aVert.getD a 0)).toFinset := by
              rw [← haS.2.2, hu.2.2]; exact Finset.mem_image_of_mem _ hlv
            rw [hVA.adh_eq _ hactU.1.1] at hg_adh
            wr_set uNbr : S.ActiveNode := (φ ⟨⟨l, hl_cap, hl_info.2.1⟩, hld⟩).1
            have huNbr_adj : S.activeTree.Adj tNode uNbr := (φ ⟨⟨l, hl_cap, hl_info.2.1⟩, hld⟩).2
            have hvS := hV.te_valid _ hactU.1.1
            have hg_tu : S.vGlob.getD lv 0 ∈ hV.toSBD.adh tNode uNbr := by
              have hop_u : S.hNode.getD (S.hOpp.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0 = uNbr.1 :=
                (hphi_val ⟨⟨l, hl_cap, hl_info.2.1⟩, hld⟩).symm
              rcases hactU.1.2 with c | c
              · have h0 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0,
                    lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ : S.ActiveNode) = tNode :=
                  Subtype.ext ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hactU.2)
                have h1 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 + 1) 0,
                    lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ : S.ActiveNode) = uNbr :=
                  Subtype.ext (by dsimp only; rw [← hvS.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hop_u])
                rwa [h0, h1] at hg_adh
              · have h1 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0 + 1) 0,
                    lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ : S.ActiveNode) = tNode :=
                  Subtype.ext ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hactU.2)
                have h0 : (⟨S.hNode.getD (2 * S.hEdge.getD (S.eToH.getD (St.nLeafEdge.getD l 0) 0) 0) 0,
                    lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ : S.ActiveNode) = uNbr :=
                  Subtype.ext (by dsimp only; rw [← hvS.2.2.2.2.2.2.1, ← congrArg (fun k => S.hOpp.getD k 0) c, hop_u])
                rw [h0, h1] at hg_adh; exact (hV.toSBD.adh_symm (s := tNode) (t := uNbr) huNbr_adj) ▸ hg_adh
            have hbd := torso_bd_singleton_eq_inc hV.toSBD ht_deg huNbr_adj
            have hg_inc : S.vGlob.getD lv 0 ∈ (hV.toSBD.torso tNode).inc uNbr := by
              change S.vGlob.getD lv 0 ∈ hV.toSBD.adh uNbr tNode
              exact (hV.toSBD.adh_symm (s := uNbr) (t := tNode) huNbr_adj.symm) ▸ hg_tu
            rw [← hbd, HGraph.mem_bd] at hg_inc
            obtain ⟨u2, hu2_e, hu2_ne, hg_u2⟩ := hg_inc.2
            have hu2_ne' : u2 ≠ uNbr := fun h => hu2_ne (Finset.mem_singleton.mpr h)
            have hu2_adj : S.activeTree.Adj tNode u2 := (SimpleGraph.mem_neighborFinset ..).mp hu2_e
            have hg_adh2 : S.vGlob.getD lv 0 ∈ hV.toSBD.adh tNode u2 :=
              (hV.toSBD.adh_symm (s := tNode) (t := u2) hu2_adj) ▸ hg_u2
            have hu2_adj' := hu2_adj
            obtain ⟨_, te2, hte2, hor2⟩ := hu2_adj'
            have hv2 := hV.te_valid te2 hte2
            have ⟨h2, hh2_mem, hh2_te, hh2_adh⟩ : ∃ h2 ∈ S.nodeHalfEdges t, S.hEdge.getD h2 0 = te2 ∧
                S.vGlob.getD lv 0 ∈ ((S.teAdhSlots te2).map (fun a => S.aVert.getD a 0)).toFinset := by
              rcases hor2 with ⟨a, b⟩ | ⟨a, b⟩
              · refine ⟨2 * te2, (hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.1.symm ▸ hte2,
                  Or.inl (by rw [hv2.2.2.2.2.2.2.2.1])⟩, a⟩, hv2.2.2.2.2.2.2.2.1, ?_⟩
                rw [hVA.adh_eq te2 hte2]
                have h0 : (⟨S.hNode.getD (2 * te2) 0, lt_of_lt_of_le hv2.1 hV.nodeNext_le, hv2.2.1⟩ : S.ActiveNode) = tNode := Subtype.ext a
                have h1 : (⟨S.hNode.getD (2 * te2 + 1) 0, lt_of_lt_of_le hv2.2.2.1 hV.nodeNext_le, hv2.2.2.2.1⟩ : S.ActiveNode) = u2 := Subtype.ext b
                rw [h0, h1]; exact hg_adh2
              · refine ⟨2 * te2 + 1, (hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.2.symm ▸ hte2,
                  Or.inr (by rw [hv2.2.2.2.2.2.2.2.2])⟩, b⟩, hv2.2.2.2.2.2.2.2.2, ?_⟩
                rw [hVA.adh_eq te2 hte2]
                have h0 : (⟨S.hNode.getD (2 * te2) 0, lt_of_lt_of_le hv2.1 hV.nodeNext_le, hv2.2.1⟩ : S.ActiveNode) = u2 := Subtype.ext a
                have h1 : (⟨S.hNode.getD (2 * te2 + 1) 0, lt_of_lt_of_le hv2.2.2.1 hV.nodeNext_le, hv2.2.2.2.1⟩ : S.ActiveNode) = tNode := Subtype.ext b
                rw [h0, h1]; exact (hV.toSBD.adh_symm (s := tNode) (t := u2) hu2_adj) ▸ hg_adh2
            have ha2 := hV.arena_edge_of_half tNode ht_deg h2 hh2_mem
            rw [← hh2_te, ← ha2.2.2] at hh2_adh
            obtain ⟨lv2, hlv2, hvg2⟩ := Finset.mem_image.mp hh2_adh
            have he2_in : S.hTorsoE.getD h2 0 ∈ S.torsoEdgeSet t :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨h2, hh2_mem, rfl⟩)
            have hlv_eq : lv2 = lv := hV.arena_vGlob_inj tNode ht_deg
              lv2 (HGraph.mem_edgeVerts.mpr ⟨_, he2_in, hlv2⟩)
              lv (HGraph.mem_edgeVerts.mpr ⟨_, hu.1, hlv⟩) hvg2
            subst hlv_eq
            have he2_ne : S.hTorsoE.getD h2 0 ≠ St.nLeafEdge.getD l 0 := by
              intro heq
              have hh2_eq : h2 = S.eToH.getD (St.nLeafEdge.getD l 0) 0 := by rw [← ha2.2.1, heq]
              have hop_u2 : S.hNode.getD (S.hOpp.getD h2 0) 0 = u2.1 := by
                rcases hor2 with ⟨a, b⟩ | ⟨a, b⟩
                · have h2eq : h2 = 2 * te2 := hdll_t.2.2.2 h2 hh2_mem (2 * te2)
                    ((hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.1.symm ▸ hte2, Or.inl (by rw [hv2.2.2.2.2.2.2.2.1])⟩, a⟩)
                    (by
                      have hact2 := (hdll_t.2.2.1 h2).mp hh2_mem
                      rcases hact2.1.2 with c | c
                      · rw [hh2_te] at c; rw [c]
                      · rw [hh2_te] at c; exact (hv2.2.2.2.2.1 (a.trans ((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hact2.2).symm)).elim)
                  rw [h2eq, hv2.2.2.2.2.2.1, b]
                · have h2eq : h2 = 2 * te2 + 1 := hdll_t.2.2.2 h2 hh2_mem (2 * te2 + 1)
                    ((hdll_t.2.2.1 _).mpr ⟨⟨hv2.2.2.2.2.2.2.2.2.symm ▸ hte2, Or.inr (by rw [hv2.2.2.2.2.2.2.2.2])⟩, b⟩)
                    (by
                      have hact2 := (hdll_t.2.2.1 h2).mp hh2_mem
                      rcases hact2.1.2 with c | c
                      · rw [hh2_te] at c; exact (hv2.2.2.2.2.1 (((congrArg (fun k => S.hNode.getD k 0) c).symm.trans hact2.2).trans b.symm)).elim
                      · rw [hh2_te] at c; rw [c])
                  rw [h2eq, hv2.2.2.2.2.2.2.1, a]
              have : u2 = uNbr := Subtype.ext (hop_u2.symm.trans (by rw [hh2_eq]; exact (hphi_val ⟨⟨l, hl_cap, hl_info.2.1⟩, hld⟩).symm))
              exact hu2_ne' this
            exact ⟨S.hTorsoE.getD h2 0, he2_in, he2_ne, by rwa [SBDState.torsoHGraph_inc_of_mem he2_in]⟩
        rw [← hlenS, ← hlenSt, ← hhs_eq, Finset.card_image_of_injOn hinjSt]
    -- Finish sum equality via `Finset.sum_bij` (using the same surjectivity/injectivity of `f`!)
    refine Finset.sum_bij (fun hSt _ => f hSt)
      (fun hSt hhSt => List.mem_toFinset.mpr (hf_len hSt (List.mem_toFinset.mp hhSt)).1)
      ?_ ?_
      (fun hSt hhSt => (hf_len hSt (List.mem_toFinset.mp hhSt)).2.symm)
    · -- `f` injective on `(St.nodeHalfEdges x).toFinset`
      intro h1 hh1 h2 hh2 heq
      rw [List.mem_toFinset] at hh1 hh2
      have ha1 := (hdllSt.2.2.1 h1).mp hh1; have ha2 := (hdllSt.2.2.1 h2).mp hh2
      -- Same injectivity argument: `f h1 = f h2` implies `h1 = h2`
      have hm1 := (hf_len h1 hh1).1; have hm2 := (hf_len h2 hh2).1
      by_cases hi1 : isIntTE St (St.hEdge.getD h1 0) <;> by_cases hi2 : isIntTE St (St.hEdge.getD h2 0)
      · dsimp only [f] at heq; rw [ite_eq_left hi1, ite_eq_left hi2] at heq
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
      · -- Internal `≥ 2*S.teNext`, leaf `< 2*S.teNext`
        rw [hhe_eq, hiffX] at hm2
        have hlt2 : f h2 < 2 * S.teNext := by
          have hval_lt : ∀ l' < St.nodeNext, isLeafNode St l' → S.eToH.getD (St.nLeafEdge.getD l' 0) 0 < 2 * S.teNext :=
            fun l' hl' hlf' => (hdll_t.1.bounds _ (hleaf_to_hU l' hl' hlf').2.1).2
          have hv2 := hVt.te_valid _ ha2.1.1
          have hl2 : isLeafNode St (St.hNode.getD (St.hOpp.getD h2 0) 0) := by
            rcases ha2.1.2 with c | c
            · have hx0 : St.hNode.getD (2 * St.hEdge.getD h2 0) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha2.2
              have hl1 : St.hNode.getD (St.hOpp.getD h2 0) 0 = St.hNode.getD (2 * St.hEdge.getD h2 0 + 1) 0 := by
                rw [congrArg (fun k => St.hOpp.getD k 0) c, hv2.2.2.2.2.2.1]
              have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl1 ▸ hv2.2.2.1) hVt.nodeNext_le, hl1 ▸ hv2.2.2.2.1⟩).2
              dsimp only at h01
              have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 ≠ 0 := fun h0 =>
                hi2 ⟨ha2.1.1.1, ha2.1.1.2.1, ha2.1.1.2.2, hx0 ▸ hlX, hl1 ▸ h0⟩
              exact ⟨hl1 ▸ hv2.2.2.1, hl1 ▸ hv2.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
            · have hx1 : St.hNode.getD (2 * St.hEdge.getD h2 0 + 1) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha2.2
              have hl0 : St.hNode.getD (St.hOpp.getD h2 0) 0 = St.hNode.getD (2 * St.hEdge.getD h2 0) 0 := by
                rw [congrArg (fun k => St.hOpp.getD k 0) c, hv2.2.2.2.2.2.2.1]
              have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl0 ▸ hv2.1) hVt.nodeNext_le, hl0 ▸ hv2.2.1⟩).2
              dsimp only at h01
              have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 ≠ 0 := fun h0 =>
                hi2 ⟨ha2.1.1.1, ha2.1.1.2.1, ha2.1.1.2.2, hl0 ▸ h0, hx1 ▸ hlX⟩
              exact ⟨hl0 ▸ hv2.1, hl0 ▸ hv2.2.1, by rcases h01 with h | h <;> wr_omega⟩
          dsimp only [f]; rw [ite_eq_right hi2]; exact hval_lt _ hl2.1 hl2
        dsimp only [f] at heq hlt2; rw [ite_eq_left hi1, ite_eq_right hi2] at heq; rw [ite_eq_right hi2] at hlt2
        split_ifs at heq <;> wr_omega
      · have hv1 := hVt.te_valid _ ha1.1.1
        have hl1 : isLeafNode St (St.hNode.getD (St.hOpp.getD h1 0) 0) := by
          rcases ha1.1.2 with c | c
          · have hx0 : St.hNode.getD (2 * St.hEdge.getD h1 0) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha1.2
            have hl1' : St.hNode.getD (St.hOpp.getD h1 0) 0 = St.hNode.getD (2 * St.hEdge.getD h1 0 + 1) 0 := by
              rw [congrArg (fun k => St.hOpp.getD k 0) c, hv1.2.2.2.2.2.1]
            have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl1' ▸ hv1.2.2.1) hVt.nodeNext_le, hl1' ▸ hv1.2.2.2.1⟩).2
            dsimp only at h01
            have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 ≠ 0 := fun h0 =>
              hi1 ⟨ha1.1.1.1, ha1.1.1.2.1, ha1.1.1.2.2, hx0 ▸ hlX, hl1' ▸ h0⟩
            exact ⟨hl1' ▸ hv1.2.2.1, hl1' ▸ hv1.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
          · have hx1 : St.hNode.getD (2 * St.hEdge.getD h1 0 + 1) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha1.2
            have hl0' : St.hNode.getD (St.hOpp.getD h1 0) 0 = St.hNode.getD (2 * St.hEdge.getD h1 0) 0 := by
              rw [congrArg (fun k => St.hOpp.getD k 0) c, hv1.2.2.2.2.2.2.1]
            have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl0' ▸ hv1.1) hVt.nodeNext_le, hl0' ▸ hv1.2.1⟩).2
            dsimp only at h01
            have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 ≠ 0 := fun h0 =>
              hi1 ⟨ha1.1.1.1, ha1.1.1.2.1, ha1.1.1.2.2, hl0' ▸ h0, hx1 ▸ hlX⟩
            exact ⟨hl0' ▸ hv1.1, hl0' ▸ hv1.2.1, by rcases h01 with h | h <;> wr_omega⟩
        have hlt1 := (hdll_t.1.bounds _ (hleaf_to_hU _ hl1.1 hl1).2.1).2
        dsimp only [f] at heq; rw [ite_eq_right hi1, ite_eq_left hi2] at heq
        split_ifs at heq <;> wr_omega
      · dsimp only [f] at heq; rw [ite_eq_right hi1, ite_eq_right hi2] at heq
        have mkL : ∀ h', h' ∈ St.nodeHalfEdges x.1.1 → ¬ isIntTE St (St.hEdge.getD h' 0) →
            isLeafNode St (St.hNode.getD (St.hOpp.getD h' 0) 0) := by
          intro h' hh' hi'
          have ha' := (hdllSt.2.2.1 h').mp hh'; have hv' := hVt.te_valid _ ha'.1.1
          rcases ha'.1.2 with c | c
          · have hx0 : St.hNode.getD (2 * St.hEdge.getD h' 0) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha'.2
            have hl1' : St.hNode.getD (St.hOpp.getD h' 0) 0 = St.hNode.getD (2 * St.hEdge.getD h' 0 + 1) 0 := by
              rw [congrArg (fun k => St.hOpp.getD k 0) c, hv'.2.2.2.2.2.1]
            have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl1' ▸ hv'.2.2.1) hVt.nodeNext_le, hl1' ▸ hv'.2.2.2.1⟩).2
            dsimp only at h01
            have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h' 0) 0) 0 ≠ 0 := fun h0 =>
              hi' ⟨ha'.1.1.1, ha'.1.1.2.1, ha'.1.1.2.2, hx0 ▸ hlX, hl1' ▸ h0⟩
            exact ⟨hl1' ▸ hv'.2.2.1, hl1' ▸ hv'.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
          · have hx1 : St.hNode.getD (2 * St.hEdge.getD h' 0 + 1) 0 = x.1.1 := (congrArg (fun k => St.hNode.getD k 0) c).symm.trans ha'.2
            have hl0' : St.hNode.getD (St.hOpp.getD h' 0) 0 = St.hNode.getD (2 * St.hEdge.getD h' 0) 0 := by
              rw [congrArg (fun k => St.hOpp.getD k 0) c, hv'.2.2.2.2.2.2.1]
            have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl0' ▸ hv'.1) hVt.nodeNext_le, hl0' ▸ hv'.2.1⟩).2
            dsimp only at h01
            have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD h' 0) 0) 0 ≠ 0 := fun h0 =>
              hi' ⟨ha'.1.1.1, ha'.1.1.2.1, ha'.1.1.2.2, hl0' ▸ h0, hx1 ▸ hlX⟩
            exact ⟨hl0' ▸ hv'.1, hl0' ▸ hv'.2.1, by rcases h01 with h | h <;> wr_omega⟩
        have hl1 := mkL h1 hh1 hi1; have hl2 := mkL h2 hh2 hi2
        have hu1 := hleaf_to_hU _ hl1.1 hl1; have hu2 := hleaf_to_hU _ hl2.1 hl2
        have he_eq : St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 =
            St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 := by rw [← hu1.2.2, heq, hu2.2.2]
        have hl_eq : St.hNode.getD (St.hOpp.getD h1 0) 0 = St.hNode.getD (St.hOpp.getD h2 0) 0 := by
          have hd1 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hl1.1 hVt.nodeNext_le, hl1.2.1⟩).1.mp hl1.2.2
          have hd2 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hl2.1 hVt.nodeNext_le, hl2.2.1⟩).1.mp hl2.2.2
          exact congrArg Subtype.val (hVt.leaf_inj _ _ hd1 hd2 he_eq)
        exact hdllSt.2.2.2 h1 hh1 h2 hh2 hl_eq
    · -- `f` surjective onto `(S'.nodeHalfEdges (inr x)).toFinset`
      intro h hh
      rw [List.mem_toFinset, hhe_eq, hiffX] at hh
      rcases hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl, hlf, hxv, rfl⟩
      · have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
        rcases hdir with ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩
        · refine ⟨2 * te, List.mem_toFinset.mpr ((hdllSt.2.2.1 _).mpr
            ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hx0⟩), ?_⟩
          dsimp only [f]; rw [hv.2.2.2.2.2.2.2.1, ite_eq_left hint, ite_eq_left rfl]
        · refine ⟨2 * te + 1, List.mem_toFinset.mpr ((hdllSt.2.2.1 _).mpr
            ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hx1⟩), ?_⟩
          dsimp only [f]; rw [hv.2.2.2.2.2.2.2.2, ite_eq_left hint, ite_eq_right (by wr_omega)]
      · have hlopp := leaf_opp_internal hVt hintEx hlf
        wr_set hV := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
        have hm : hV ∈ St.nodeHalfEdges x.1.1 := hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2
        have hnot_int : ¬ isIntTE St (St.hEdge.getD hV 0) := by
          intro hint
          have hv := hVt.te_valid (St.hEdge.getD hV 0) ⟨hint.1, hint.2.1, hint.2.2.1⟩
          have hact := (hdllSt.2.2.1 hV).mp hm
          rcases hact.1.2 with c | c
          · have heqL : St.hNode.getD (2 * St.hEdge.getD hV 0 + 1) 0 = l := by
              rw [← hv.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]
            have h0 := hint.2.2.2.2; rw [heqL] at h0; have := hlf.2.2; wr_omega
          · have heqL : St.hNode.getD (2 * St.hEdge.getD hV 0) 0 = l := by
              rw [← hv.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]
            have h0 := hint.2.2.2.1; rw [heqL] at h0; have := hlf.2.2; wr_omega
        refine ⟨hV, List.mem_toFinset.mpr hm, ?_⟩
        dsimp only [f]; rw [ite_eq_right hnot_int, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]


end MinorDecomp
