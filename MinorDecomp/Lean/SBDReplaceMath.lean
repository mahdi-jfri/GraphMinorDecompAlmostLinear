module

public import MinorDecomp.Lean.SBDReplaceHelpers
public import MinorDecomp.Lean.SBDReplaceSteps
public import MinorDecomp.Lean.SBDReplaceRewire
public import MinorDecomp.Lean.SBDReplaceBfs
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical validity for Korhonen, Lemmas 8.5 and 8.6

Defines `IsReplacedState` summarizing the 5-phase output of `sbdReplaceNode`
(`sbdCopyVertsOffset` → `sbdCopyIntNodes` → `sbdCopyIntEdges` → `sbdRewireLeaves` →
`sbdRecomputeSubtreePar`), proves:
1. `isReplacedState_valid` (in `SBDReplaceValid.lean`): `S'.ValidAdh G`.
2. `isReplacedState_other_torsoHGraph_eq`: for every active internal node `t' ≠ t` of `S`,
   `S'.torsoHGraph t' = S.torsoHGraph t'`, enabling Lemma 8.6's sequential refinement over a set
   `Y ⊆ V_int(𝒯)`.
3. `torsoHGraph_card_and_size`: the stored torso has as many hyperedges as the abstract torso,
   and its size is at most the size of the abstract torso.
-/

@[expose] public section

namespace MinorDecomp

/-- Extract the underlying `S.Valid G` witness from `S.ValidAdh G`. -/
lemma SBDState.ValidAdh.valid {G : HGraph ℕ ℕ} {S : SBDState} (h : S.ValidAdh G) : S.Valid G :=
  h.elim fun hV _ => hV

/-- Extract the adhesion-accuracy equation from `S.ValidAdh G`. -/
lemma SBDState.ValidAdh.adh_eq {G : HGraph ℕ ℕ} {S : SBDState} (h : S.ValidAdh G)
    (te : ℕ) (hte : S.isActiveTE te) :
    ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset =
      (h.valid.toSBD).adh
        ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le (h.valid.te_valid te hte).1 h.valid.nodeNext_le,
          (h.valid.te_valid te hte).2.1⟩
        ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (h.valid.te_valid te hte).2.2.1 h.valid.nodeNext_le,
          (h.valid.te_valid te hte).2.2.2.1⟩ := by
  obtain ⟨hV, hadh⟩ := h
  exact hadh te hte

/-- Projection alias for `SBDState.arena_inc_card_eq_adhLen`. -/
lemma SBDState.Valid.card_inc_eq_adhLen {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {x : S.ActiveNode} (hx : 2 ≤ S.activeTree.degree x) {h : ℕ} (hh : h ∈ S.nodeHalfEdges x.1) :
    (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card = S.teAdhLen.getD (S.hEdge.getD h 0) 0 :=
  SBDState.arena_inc_card_eq_adhLen hV hx hh

/-- Projection alias for `SBDState.nSize_eq_torso_size`. -/
lemma SBDState.ValidAdh.nSize_eq_torso_size {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {x : S.ActiveNode} (hx : 2 ≤ S.activeTree.degree x) :
    S.nSize.getD x.1 0 = (hVA.valid.toSBD.torso x).size := by
  obtain ⟨hV, hadh⟩ := hVA
  exact SBDState.nSize_eq_torso_size hV hadh hx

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

/-! ## Helper lemmas on valid SBD stores and supercubic trees -/

/-- Every active internal node of a valid SBD store `S` has degree at least `3`, hence its torso
hypergraph has at least `3` edges, and any valid refinement `St` of `S.torsoHGraph t` has at least
one active internal node. -/
lemma exists_int_of_refinement {G : HGraph ℕ ℕ} {S St : SBDState}
    (hV : S.Valid G) {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVt : St.Valid (S.torsoHGraph t)) :
    ∃ x < St.nodeNext, St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 := by
  have ht3 : 3 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩ :=
    (hV.supercubic ⟨t, ht_cap, ht_act⟩).resolve_left (by wr_omega)
  have hdll := hV.node_dll t ht_cap ht_act
  -- Build 3 distinct arena edges in `S.torsoEdgeSet t` from 3 distinct neighbors of `t`
  have hcard_nbr : 3 ≤ (S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ht3
  have hcard_he : 3 ≤ (S.nodeHalfEdges t).length := by
    -- Every neighbor `y` of `t` gives a half-edge `h ∈ S.nodeHalfEdges t` with `hNode[hOpp[h]] = y.1`.
    have hmap : ∀ y ∈ S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩,
        ∃ h ∈ S.nodeHalfEdges t, S.hNode.getD (S.hOpp.getD h 0) 0 = y.1 := by
      intro y hy
      obtain ⟨_, te, hte, hor⟩ := (SimpleGraph.mem_neighborFinset ..).mp hy
      have hv := hV.te_valid te hte
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨2 * te, (hdll.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ hte,
          Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, h1⟩, by rw [hv.2.2.2.2.2.1, h2]⟩
      · refine ⟨2 * te + 1, (hdll.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ hte,
          Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, h2⟩, by rw [hv.2.2.2.2.2.2.1, h1]⟩
    have hle : (S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩).card ≤
        ((S.nodeHalfEdges t).map (fun h => S.hNode.getD (S.hOpp.getD h 0) 0)).toFinset.card := by
      have hsub' : (S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩).image Subtype.val ⊆
          ((S.nodeHalfEdges t).map (fun h => S.hNode.getD (S.hOpp.getD h 0) 0)).toFinset := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨h, hh, hhy⟩ := hmap y hy
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, hhy⟩)
      calc (S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩).card
          = ((S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ _ := Finset.card_le_card hsub'
    calc 3 ≤ (S.activeTree.neighborFinset ⟨t, ht_cap, ht_act⟩).card := hcard_nbr
      _ ≤ ((S.nodeHalfEdges t).map (fun h => S.hNode.getD (S.hOpp.getD h 0) 0)).toFinset.card := hle
      _ ≤ ((S.nodeHalfEdges t).map (fun h => S.hNode.getD (S.hOpp.getD h 0) 0)).length := List.toFinset_card_le _
      _ = (S.nodeHalfEdges t).length := List.length_map _
  -- `hTorsoE` is injective on `S.nodeHalfEdges t` via `eToH`
  have hcard_edges : 3 ≤ (S.torsoEdgeSet t).card := by
    have hinj : Set.InjOn (fun h => S.hTorsoE.getD h 0) (S.nodeHalfEdges t).toFinset := by
      intro h₁ hh₁ h₂ hh₂ heq
      rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
      have ha1 := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h₁ hh₁).2.1
      have ha2 := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h₂ hh₂).2.1
      dsimp only at heq
      rw [← ha1, heq, ha2]
    have hnd := hdll.1.nodup
    have hset : S.torsoEdgeSet t = (S.nodeHalfEdges t).toFinset.image (fun h => S.hTorsoE.getD h 0) := by
      ext e; simp [SBDState.torsoEdgeSet]
    rw [hset, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]
    exact hcard_he
  -- Hence `St` has at least 3 distinct active leaves, so `Fintype.card St.ActiveNode ≥ 3`
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23⟩ :
      ∃ e₁ ∈ (S.torsoHGraph t).edges, ∃ e₂ ∈ (S.torsoHGraph t).edges, ∃ e₃ ∈ (S.torsoHGraph t).edges,
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
    obtain ⟨e₁, he₁, e₂, he₂, h12⟩ := Finset.one_lt_card.mp (by wr_omega : 1 < (S.torsoEdgeSet t).card)
    have hpos : 0 < ((S.torsoEdgeSet t).erase e₁ |>.erase e₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, he₂⟩),
        Finset.card_erase_of_mem he₁]; wr_omega
    obtain ⟨e₃, he₃⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, Finset.mem_erase] at he₃
    exact ⟨e₁, he₁, e₂, he₂, e₃, he₃.2.2, h12, Ne.symm he₃.2.1, Ne.symm he₃.1⟩
  obtain ⟨x₁, hx₁d, hx₁e⟩ := hVt.leaf_surj e₁ he₁
  obtain ⟨x₂, hx₂d, hx₂e⟩ := hVt.leaf_surj e₂ he₂
  obtain ⟨x₃, hx₃d, hx₃e⟩ := hVt.leaf_surj e₃ he₃
  have hx12 : x₁ ≠ x₂ := fun h => h12 (by rw [← hx₁e, h, hx₂e])
  have hx13 : x₁ ≠ x₃ := fun h => h13 (by rw [← hx₁e, h, hx₃e])
  have hx23 : x₂ ≠ x₃ := fun h => h23 (by rw [← hx₂e, h, hx₃e])
  -- In the tree `St.activeTree`, the unique path from `x₁` to `x₂` and from `x₁` to `x₃` cannot
  -- have every vertex of degree ≤ 1: take the first step `y` from `x₁` on the path to `x₂`.
  obtain ⟨p, hp⟩ := (hVt.isTree.existsUnique_path x₁ x₂).exists
  have hex_int : ∃ x : St.ActiveNode, 2 ≤ St.activeTree.degree x := by
    cases p with
    | nil => exact (hx12 rfl).elim
    | @cons _ y _ hxy p' =>
      cases p' with
      | nil =>
        obtain ⟨q, hq⟩ := (hVt.isTree.existsUnique_path x₁ x₃).exists
        cases q with
        | nil => exact (hx13 rfl).elim
        | @cons _ z _ hxz q' =>
          by_cases hzy : z = x₂
          · subst hzy
            cases q' with
            | nil => exact (hx23 rfl).elim
            | @cons _ w _ hyw _ =>
              have hne_wx1 : w ≠ x₁ := by
                intro h; subst h
                have hnd := hq.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support _))
              refine ⟨z, ?_⟩
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.one_lt_card.mpr ⟨x₁, (SimpleGraph.mem_neighborFinset ..).mpr hxy.symm,
                w, (SimpleGraph.mem_neighborFinset ..).mpr hyw, hne_wx1.symm⟩
          · refine ⟨x₁, ?_⟩
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.one_lt_card.mpr ⟨x₂, (SimpleGraph.mem_neighborFinset ..).mpr hxy,
              z, (SimpleGraph.mem_neighborFinset ..).mpr hxz, Ne.symm hzy⟩
      | @cons _ w _ hyw _ =>
        have hne_wx1 : w ≠ x₁ := by
          intro h; subst h
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support _))
        refine ⟨y, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨x₁, (SimpleGraph.mem_neighborFinset ..).mpr hxy.symm,
          w, (SimpleGraph.mem_neighborFinset ..).mpr hyw, hne_wx1.symm⟩
  obtain ⟨x, hxd⟩ := hex_int
  have hxl : St.nIsLeaf.getD x.1 0 = 0 := by
    have h01 := (hVt.leaf_flag x).2
    have hne1 : St.nIsLeaf.getD x.1 0 ≠ 1 := fun h1 => by
      have := (hVt.leaf_flag x).1.mp h1; wr_omega
    rcases h01 with h | h <;> wr_omega
  exact ⟨x.1, hVt.active_lt x.1 x.2.1 x.2.2, x.2.2, hxl⟩

/-- Every active node `x` in a valid SBD store satisfies `S.nDeg[x] = S.activeTree.degree x`. -/
lemma SBDState.Valid.nDeg_eq_degree {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    (x : S.ActiveNode) : S.nDeg.getD x.1 0 = S.activeTree.degree x := by
  have hdll := hV.node_dll x.1 x.2.1 x.2.2
  have hnd := hdll.1.nodup
  let toNbr : ℕ → S.ActiveNode := fun h =>
    if hh : h ∈ S.nodeHalfEdges x.1 then
      let hact := (hdll.2.2.1 h).mp hh
      let te := S.hEdge.getD h 0
      let hv := hV.te_valid te hact.1.1
      if h2 : h = 2 * te then
        ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩
      else
        ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩
    else x
  have hval_opp : ∀ h (hh : h ∈ S.nodeHalfEdges x.1),
      (toNbr h).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := by
    intro h hh
    have hact := (hdll.2.2.1 h).mp hh
    have hv := hV.te_valid (S.hEdge.getD h 0) hact.1.1
    dsimp only [toNbr]; rw [dite_eq_left hh]
    rcases hact.1.2 with h2 | h2
    · rw [dite_eq_left h2]; exact (congrArg (fun k => S.hNode.getD k 0) ((congrArg (fun k => S.hOpp.getD k 0) h2).trans hv.2.2.2.2.2.1)).symm
    · have hne : h ≠ 2 * S.hEdge.getD h 0 := by wr_omega
      rw [dite_eq_right hne]; exact (congrArg (fun k => S.hNode.getD k 0) ((congrArg (fun k => S.hOpp.getD k 0) h2).trans hv.2.2.2.2.2.2.1)).symm
  have hbij : (S.nodeHalfEdges x.1).toFinset.image toNbr = S.activeTree.neighborFinset x := by
    ext y; simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hact := (hdll.2.2.1 h).mp hh
      have hv := hV.te_valid (S.hEdge.getD h 0) hact.1.1
      dsimp only [toNbr]; rw [dite_eq_left hh]
      rcases hact.1.2 with h2 | h2
      · rw [dite_eq_left h2]
        have hx1 : S.hNode.getD (2 * S.hEdge.getD h 0) 0 = x.1 :=
          (congrArg (fun k => S.hNode.getD k 0) h2).symm.trans hact.2
        exact ⟨fun heq => hv.2.2.2.2.1 (hx1.trans (congrArg Subtype.val heq)), _, hact.1.1, Or.inl ⟨hx1, rfl⟩⟩
      · have hne : h ≠ 2 * S.hEdge.getD h 0 := by wr_omega
        rw [dite_eq_right hne]
        have hx1 : S.hNode.getD (2 * S.hEdge.getD h 0 + 1) 0 = x.1 :=
          (congrArg (fun k => S.hNode.getD k 0) h2).symm.trans hact.2
        exact ⟨fun heq => hv.2.2.2.2.1 ((congrArg Subtype.val heq).symm.trans hx1.symm), _, hact.1.1, Or.inr ⟨rfl, hx1⟩⟩
    · rintro ⟨_, te, hte, hor⟩
      have hv := hV.te_valid te hte
      rcases hor with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
      · have h2t : 2 * te ∈ S.nodeHalfEdges x.1 := (hdll.2.2.1 _).mpr
          ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ hte, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hu⟩
        refine ⟨2 * te, h2t, Subtype.ext ?_⟩
        rw [hval_opp _ h2t, hv.2.2.2.2.2.1, hv']
      · have h2t : 2 * te + 1 ∈ S.nodeHalfEdges x.1 := (hdll.2.2.1 _).mpr
          ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ hte, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, hv'⟩
        refine ⟨2 * te + 1, h2t, Subtype.ext ?_⟩
        rw [hval_opp _ h2t, hv.2.2.2.2.2.2.1, hu]
  have hinj : Set.InjOn toNbr (S.nodeHalfEdges x.1).toFinset := by
    intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
    have hval := congrArg Subtype.val heq
    rw [hval_opp h₁ hh₁, hval_opp h₂ hh₂] at hval
    exact hdll.2.2.2 h₁ hh₁ h₂ hh₂ hval
  rw [← hdll.2.1, ← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injOn hinj,
    hbij, SimpleGraph.card_neighborFinset_eq_degree]

/-- Two distinct active half-edges of `t` in `S` have distinct opposite nodes and distinct
`hTorsoE` arena edges. -/
lemma SBDState.Valid.torsoEdge_inj {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ S.nodeHalfEdges t) (hh₂ : h₂ ∈ S.nodeHalfEdges t)
    (heq : S.hTorsoE.getD h₁ 0 = S.hTorsoE.getD h₂ 0) : h₁ = h₂ := by
  have ha1 := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h₁ hh₁).2.1
  have ha2 := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h₂ hh₂).2.1
  rw [← ha1, heq, ha2]

/-- In a valid SBD store, if `x` is active internal (`nIsLeaf[x] = 0`), then `2 ≤ degree x`. -/
lemma SBDState.Valid.deg_ge2_of_isLeaf_zero {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    (x : S.ActiveNode) (h0 : S.nIsLeaf.getD x.1 0 = 0) : 2 ≤ S.activeTree.degree x := by
  by_contra hlt
  have h1 := (hV.leaf_flag x).1.mpr (by wr_omega)
  wr_omega

/-- Every active internal node `x` of `St` gets mapped strictly into `[S.nodeNext, S.nodeNext + countIntNodes St St.nodeNext)`. -/
lemma countIntNodes_inj {St : SBDState} {x₁ x₂ : ℕ}
    (ha₁ : St.nActive.getD x₁ 0 = 1) (hl₁ : St.nIsLeaf.getD x₁ 0 = 0)
    (ha₂ : St.nActive.getD x₂ 0 = 1) (hl₂ : St.nIsLeaf.getD x₂ 0 = 0)
    (heq : countIntNodes St x₁ = countIntNodes St x₂) : x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | hEq | hgt
  · have := countIntNodes_lt_of_int St hlt ⟨ha₁, hl₁⟩; wr_omega
  · exact hEq
  · have := countIntNodes_lt_of_int St hgt ⟨ha₂, hl₂⟩; wr_omega

/-- Every `x' ∈ [S.nodeNext, S.nodeNext + countIntNodes St St.nodeNext)` is the image
`S.nodeNext + countIntNodes St x` of a unique active internal node `x < St.nodeNext`. -/
lemma exists_int_of_countIntNodes (St : SBDState) :
    ∀ k c, c < countIntNodes St k →
      ∃ x < k, St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 ∧ countIntNodes St x = c := by
  intro k
  induction k with
  | zero => intro c hc; simp [countIntNodes] at hc
  | succ k ih =>
    intro c hc
    unfold countIntNodes at hc
    split_ifs at hc with h
    · by_cases hlt : c < countIntNodes St k
      · obtain ⟨x, hx, ha, hl, hcx⟩ := ih c hlt
        exact ⟨x, by wr_omega, ha, hl, hcx⟩
      · exact ⟨k, by wr_omega, h.1, h.2, by wr_omega⟩
    · obtain ⟨x, hx, ha, hl, hcx⟩ := ih c hc
      exact ⟨x, by wr_omega, ha, hl, hcx⟩

/-- Every `te' ∈ [teNext0, teNext0 + countIntEdges St St.teNext)` is the image of a unique
internal tree edge `te < St.teNext`. -/
lemma exists_intTE_of_countIntEdges (St : SBDState) :
    ∀ k c, c < countIntEdges St k →
      ∃ te < k, isIntTE St te ∧ countIntEdges St te = c := by
  intro k
  induction k with
  | zero => intro c hc; simp [countIntEdges] at hc
  | succ k ih =>
    intro c hc
    unfold countIntEdges at hc
    split_ifs at hc with h
    · by_cases hlt : c < countIntEdges St k
      · obtain ⟨te, hte, hint, hce⟩ := ih c hlt
        exact ⟨te, by wr_omega, hint, hce⟩
      · exact ⟨k, by wr_omega, h, by wr_omega⟩
    · obtain ⟨te, hte, hint, hce⟩ := ih c hc
      exact ⟨te, by wr_omega, hint, hce⟩

/-! ## Compact post-state witness `IsReplacedState` -/

/-- Complete concrete witness summarizing the 5-phase state transition `S ↦ S'` of
`sbdReplaceNode` replacing internal node `t` by refinement store `St`. -/
structure IsReplacedState (S St S' : SBDState) (t : ℕ) (nodeMap : List ℕ) : Prop where
  structV : S'.StructValid
  caps : S'.capN = S.capN ∧ S'.capTE = S.capTE ∧ S'.capA = S.capA ∧
    S'.capVG = S.capVG ∧ S'.hg.capV = S.hg.capV ∧ S'.hg.capE = S.hg.capE ∧ S'.hg.capI = S.hg.capI
  nodeNext_eq : S'.nodeNext = S.nodeNext + countIntNodes St St.nodeNext
  teNext_eq : S'.teNext = S.teNext + countIntEdges St St.teNext
  adhNext_eq : S'.adhNext = S.adhNext + sumIntEdgeAdh St St.teNext
  vNext_eq : S'.vNext = S.vNext + St.vNext
  vGlob_old : ∀ lv < S.vNext, S'.vGlob.getD lv 0 = S.vGlob.getD lv 0
  vGlob_new : ∀ i < St.vNext, S'.vGlob.getD (S.vNext + i) 0 = S.vGlob.getD (St.vGlob.getD i 0) 0
  -- Nodes `< S.nodeNext` (other than `t`) preserved; `t` deactivated; new internal nodes copied
  node_t_deact : S'.nActive.getD t 0 = 0 ∧ S'.nEdgeHead.getD t 0 = 0
  node_old : ∀ y < S.nodeNext, y ≠ t →
    S'.nActive.getD y 0 = S.nActive.getD y 0 ∧ S'.nIsLeaf.getD y 0 = S.nIsLeaf.getD y 0 ∧
    S'.nLeafEdge.getD y 0 = S.nLeafEdge.getD y 0 ∧ S'.nDeg.getD y 0 = S.nDeg.getD y 0 ∧
    S'.nSize.getD y 0 = S.nSize.getD y 0 ∧ S'.nParEdge.getD y 0 = S.nParEdge.getD y 0 ∧
    S'.nEdgeHead.getD y 0 = S.nEdgeHead.getD y 0
  node_hi : ∀ y, S'.nodeNext ≤ y → y < S.capN → S'.nActive.getD y 0 = S.nActive.getD y 0
  node_new : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
    let x' := S.nodeNext + countIntNodes St x
    nodeMap.getD x 0 = x' ∧
    S'.nActive.getD x' 0 = 1 ∧ S'.nIsLeaf.getD x' 0 = 0 ∧
    S'.nDeg.getD x' 0 = St.nDeg.getD x 0 ∧ S'.nSize.getD x' 0 = St.nSize.getD x 0
  -- Tree edges `< S.teNext` preserved in activity/adhesion/hOpp/hEdge; new internal edges copied; hi preserved
  te_old : ∀ te < S.teNext,
    S'.teActive.getD te 0 = S.teActive.getD te 0 ∧
    S'.teAdhHead.getD te 0 = S.teAdhHead.getD te 0 ∧
    S'.teAdhLen.getD te 0 = S.teAdhLen.getD te 0 ∧
    S'.hOpp.getD (2 * te) 0 = S.hOpp.getD (2 * te) 0 ∧
    S'.hOpp.getD (2 * te + 1) 0 = S.hOpp.getD (2 * te + 1) 0 ∧
    S'.hEdge.getD (2 * te) 0 = S.hEdge.getD (2 * te) 0 ∧
    S'.hEdge.getD (2 * te + 1) 0 = S.hEdge.getD (2 * te + 1) 0
  adh_old : ∀ s < S.adhNext, S'.aVert.getD s 0 = S.aVert.getD s 0 ∧ S'.aNext.getD s 0 = S.aNext.getD s 0
  -- Copied internal tree edges `te' = S.teNext + countIntEdges St te`
  te_new : ∀ te < St.teNext, isIntTE St te →
    let te' := S.teNext + countIntEdges St te
    let he0' := S.hg.edgeNext + 2 * countIntEdges St te
    let he1' := he0' + 1
    S'.teActive.getD te' 0 = 1 ∧
    S'.hNode.getD (2 * te') 0 = nodeMap.getD (St.hNode.getD (2 * te) 0) 0 ∧
    S'.hNode.getD (2 * te' + 1) 0 = nodeMap.getD (St.hNode.getD (2 * te + 1) 0) 0 ∧
    S'.hOpp.getD (2 * te') 0 = 2 * te' + 1 ∧ S'.hOpp.getD (2 * te' + 1) 0 = 2 * te' ∧
    S'.hEdge.getD (2 * te') 0 = te' ∧ S'.hEdge.getD (2 * te' + 1) 0 = te' ∧
    S'.teAdhLen.getD te' 0 = St.teAdhLen.getD te 0 ∧
    (∃ dstSlots, ValidSLL (S'.teAdhHead.getD te' 0) S'.aNext S'.adhNext dstSlots ∧
      dstSlots.length = St.teAdhLen.getD te 0 ∧
      dstSlots.map (fun s => S'.aVert.getD s 0) =
        ((St.teAdhSlots te).map fun s => S.vGlob.getD (St.aVert.getD s 0) 0).reverse) ∧
    he0' ∈ S'.hg.toHGraph.edges ∧ he1' ∈ S'.hg.toHGraph.edges ∧
    S'.hTorsoE.getD (2 * te') 0 = he0' ∧ S'.hTorsoE.getD (2 * te' + 1) 0 = he1' ∧
    S'.eToH.getD he0' 0 = 2 * te' ∧ S'.eToH.getD he1' 0 = 2 * te' + 1 ∧
    S'.hg.toHGraph.inc he0' = (St.hg.toHGraph.inc (St.hTorsoE.getD (2 * te) 0)).image (· + S.vNext) ∧
    S'.hg.toHGraph.inc he1' = (St.hg.toHGraph.inc (St.hTorsoE.getD (2 * te + 1) 0)).image (· + S.vNext)
  -- Rewired leaf half-edges `hU = S.eToH[St.nLeafEdge[l]]`
  rewired_leaf : ∀ l < St.nodeNext, isLeafNode St l →
    let eU := St.nLeafEdge.getD l 0
    let hU := S.eToH.getD eU 0
    let hV := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
    let heV := St.hTorsoE.getD hV 0
    let v := St.hNode.getD hV 0
    let eNew := S.hg.edgeNext + 2 * countIntEdges St St.teNext + countLeaves St l
    eNew ∈ S'.hg.toHGraph.edges ∧
    S'.hg.toHGraph.inc eNew = (St.hg.toHGraph.inc heV).image (· + S.vNext) ∧
    S'.hTorsoE.getD hU 0 = eNew ∧ S'.eToH.getD eNew 0 = hU ∧
    S'.hNode.getD hU 0 = nodeMap.getD v 0
  -- Unrewired old half-edges `< 2 * S.teNext` preserve `hNode`, `hTorsoE`, `hPrev`, `hNext`
  old_half_pres : ∀ h < 2 * S.teNext,
    (∀ l < St.nodeNext, isLeafNode St l → S.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h) →
    S'.hNode.getD h 0 = S.hNode.getD h 0 ∧ S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 ∧
    S'.hPrev.getD h 0 = S.hPrev.getD h 0 ∧ S'.hNext.getD h 0 = S.hNext.getD h 0
  -- Old arena edges outside `S.torsoEdgeSet t` preserved; cover of all arena edges in `S'`
  old_hg_pres : ∀ e ∈ S.hg.toHGraph.edges,
    (∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ≠ e) →
    e ∈ S'.hg.toHGraph.edges ∧ S'.hg.toHGraph.inc e = S.hg.toHGraph.inc e ∧ S'.eToH.getD e 0 = S.eToH.getD e 0
  hg_edges_cover : ∀ e ∈ S'.hg.toHGraph.edges,
    (e ∈ S.hg.toHGraph.edges ∧ ∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ≠ e) ∨
    (∃ te < St.teNext, isIntTE St te ∧
      (e = S.hg.edgeNext + 2 * countIntEdges St te ∨ e = S.hg.edgeNext + 2 * countIntEdges St te + 1)) ∨
    (∃ l < St.nodeNext, isLeafNode St l ∧
      e = S.hg.edgeNext + 2 * countIntEdges St St.teNext + countLeaves St l)
  -- DLL of every newly copied internal node `x' = nodeMap[x]`
  new_dll : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
    ∃ slots : List ℕ,
      ValidDLL (S'.nEdgeHead.getD (nodeMap.getD x 0) 0) S'.hPrev S'.hNext (2 * S'.teNext) slots ∧
      ∀ h, h ∈ slots ↔
        (∃ te < St.teNext, isIntTE St te ∧
          ((St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te)) ∨
           (St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te) + 1))) ∨
        (∃ l < St.nodeNext, isLeafNode St l ∧
          St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0 = x ∧
          h = S.eToH.getD (St.nLeafEdge.getD l 0) 0)
  -- Root and BFS parent orientation on `[S.nodeNext, S'.nodeNext)`
  root_and_par :
    let rNew := if S.root = t then S.nodeNext else
      let pTe := S.nParEdge.getD t 0
      if S.nodeNext ≤ S'.hNode.getD (2 * pTe) 0 then S'.hNode.getD (2 * pTe) 0
      else S'.hNode.getD (2 * pTe + 1) 0
    S'.root = (if S.root = t then rNew else S.root) ∧
    S'.nParEdge.getD rNew 0 = (if S.root = t then 0 else S.nParEdge.getD t 0) ∧
    ∃ visited : List ℕ,
      visited.Nodup ∧ 1 ≤ visited.length ∧ visited.headD 0 = rNew ∧
      (∀ z ∈ visited, S.nodeNext ≤ z ∧ z < S'.nodeNext) ∧
      (∀ z ∈ visited, ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
        nodeMap.getD x 0 = z →
        ∀ h ∈ S'.nodeHalfEdges z,
          let y := S'.hNode.getD (S'.hOpp.getD h 0) 0
          S.nodeNext ≤ y → y ∈ visited) ∧
      (∀ (i : ℕ) (hi : i < visited.length), 1 ≤ i →
        let z := visited[i]'hi
        let te := S'.nParEdge.getD z 0
        1 ≤ te ∧ te < S'.teNext ∧
        ∃ (j : ℕ) (hj : j < i), ∃ h ∈ S'.nodeHalfEdges (visited[j]'(Nat.lt_trans hj hi)),
          S'.hEdge.getD h 0 = te ∧ S'.hNode.getD (S'.hOpp.getD h 0) 0 = z)

/-! ## Proof of `isReplacedState_other_torsoHGraph_eq` -/

/-- Replacing internal node `t` leaves the `torsoHGraph` (arena edges and incidences) of every
other active internal node `t' ≠ t` of `S` completely identical! -/
theorem isReplacedState_other_torsoHGraph_eq {G : HGraph ℕ ℕ} {S St S' : SBDState}
    {t : ℕ} {nodeMap : List ℕ}
    (hV : S.Valid G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVt : St.Valid (S.torsoHGraph t))
    (hR : IsReplacedState S St S' t nodeMap)
    {t' : ℕ} (ht'_cap : t' < S.capN) (ht'_act : S.nActive.getD t' 0 = 1) (ht'_ne : t' ≠ t)
    (ht'_deg : 2 ≤ S.activeTree.degree ⟨t', ht'_cap, ht'_act⟩) :
    S'.torsoHGraph t' = S.torsoHGraph t' := by
  have ht'_lt : t' < S.nodeNext := hV.active_lt t' ht'_cap ht'_act
  have hdll_t' := hV.node_dll t' ht'_cap ht'_act
  have hdll_t := hV.node_dll t ht_cap ht_act
  -- No half-edge of `t'` is a rewired half-edge of `t`
  have hno_rew : ∀ h ∈ S.nodeHalfEdges t',
      ∀ l < St.nodeNext, isLeafNode St l → S.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h := by
    intro h hh l _ hlf heq
    have hl_cap : l < St.capN := lt_of_lt_of_le hlf.1 hVt.nodeNext_le
    have hldeg := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
    have he_mem : St.nLeafEdge.getD l 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ hldeg
    obtain ⟨h1, hh1, hh1e⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
    have he2h := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h1 hh1).2.1
    rw [hh1e] at he2h
    have hht : h ∈ S.nodeHalfEdges t := by rw [← heq, he2h]; exact hh1
    have hn1 := ((hdll_t'.2.2.1 h).mp hh).2
    have hn2 := ((hdll_t.2.2.1 h).mp hht).2
    exact ht'_ne (hn1.symm.trans hn2)
  -- Hence `S'.nodeHalfEdges t' = S.nodeHalfEdges t'`
  have hhe_eq : S'.nodeHalfEdges t' = S.nodeHalfEdges t' := by
    have hhead : S'.nEdgeHead.getD t' 0 = S.nEdgeHead.getD t' 0 := (hR.node_old t' ht'_lt ht'_ne).2.2.2.2.2.2
    have hvalid : ValidDLL (S'.nEdgeHead.getD t' 0) S'.hPrev S'.hNext (2 * S'.teNext) (S.nodeHalfEdges t') := by
      rw [hhead]
      refine validDLL_of_eq (validDLL_weaken_bound hdll_t'.1 (by rw [hR.teNext_eq]; wr_omega)) fun s hs => ?_
      have hb := hdll_t'.1.bounds s hs
      have hp := hR.old_half_pres s hb.2 (hno_rew s hs)
      exact ⟨hp.2.2.1, hp.2.2.2⟩
    exact (validSLL_eq_slotWalk (hvalid.toValidSLL.weaken (by have := hR.structV.teNext_le; wr_omega))
      (le_refl _)).symm
  -- Also no arena edge of `t'` is a leaf edge of `St` (since `eToH` would lie in `nodeHalfEdges t`)
  have hno_edge : ∀ e ∈ S.torsoEdgeSet t',
      ∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ≠ e := by
    intro e he l hl hlf heq
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have ha := (hV.arena_edge_of_half ⟨t', ht'_cap, ht'_act⟩ ht'_deg h hh).2.1
    exact hno_rew h hh l hl hlf (by rw [heq, ha])
  -- Hence `S'.torsoEdgeSet t' = S.torsoEdgeSet t'`
  have hset_eq : S'.torsoEdgeSet t' = S.torsoEdgeSet t' := by
    unfold SBDState.torsoEdgeSet
    rw [hhe_eq]
    congr 1
    exact List.map_congr_left fun h hh =>
      (hR.old_half_pres h (hdll_t'.1.bounds h hh).2 (hno_rew h hh)).2.1
  -- And incidences agree on `S.torsoEdgeSet t'`
  dsimp only [SBDState.torsoHGraph]
  have hinc_fn : (fun e => if e ∈ S'.torsoEdgeSet t' then S'.hg.toHGraph.inc e else ∅) =
      (fun e => if e ∈ S.torsoEdgeSet t' then S.hg.toHGraph.inc e else ∅) := by
    funext e
    rw [hset_eq]
    split_ifs with he
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have he_in := (hV.arena_edge_of_half ⟨t', ht'_cap, ht'_act⟩ ht'_deg h hh).1
      exact (hR.old_hg_pres _ he_in (hno_edge _ he)).2.1
    · rfl
  congr 1

/-! ## Sizes of stored torsos -/

/-- Concrete-to-abstract torso size correspondence: `(S.torsoHGraph t).edges.card = (hV.toSBD.torso tNode).edges.card`
and `(S.torsoHGraph t).size ≤ (hV.toSBD.torso tNode).size` (actually equal). -/
lemma torsoHGraph_card_and_size {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩) :
    (S.torsoHGraph t).edges.card = (hVA.valid.toSBD.torso ⟨t, ht_cap, ht_act⟩).edges.card ∧
    (S.torsoHGraph t).size ≤ (hVA.valid.toSBD.torso ⟨t, ht_cap, ht_act⟩).size := by
  have hV := hVA.valid
  have hdll := hV.node_dll t ht_cap ht_act
  have hed_card : (S.torsoHGraph t).edges.card = S.activeTree.degree ⟨t, ht_cap, ht_act⟩ := by
    change (S.torsoEdgeSet t).card = _
    have hinj : Set.InjOn (fun h => S.hTorsoE.getD h 0) (S.nodeHalfEdges t).toFinset := by
      intro h₁ hh₁ h₂ hh₂ heq
      rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
      exact hV.torsoEdge_inj ht_cap ht_act ht_deg hh₁ hh₂ heq
    have hset : S.torsoEdgeSet t = (S.nodeHalfEdges t).toFinset.image (fun h => S.hTorsoE.getD h 0) := by
      ext e; simp [SBDState.torsoEdgeSet]
    rw [hset, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hdll.1.nodup,
      hdll.2.1, hV.nDeg_eq_degree ⟨t, ht_cap, ht_act⟩]
  have habs_card : (hV.toSBD.torso ⟨t, ht_cap, ht_act⟩).edges.card = S.activeTree.degree ⟨t, ht_cap, ht_act⟩ :=
    SimpleGraph.card_neighborFinset_eq_degree (G := S.activeTree) (v := ⟨t, ht_cap, ht_act⟩)
  refine ⟨hed_card.trans habs_card.symm, ?_⟩
  -- Compare `size = |E| + ∑ |inc|`!
  unfold HGraph.size
  rw [hed_card, habs_card]
  apply Nat.add_le_add_left
  -- `∑ e ∈ S.torsoEdgeSet t, |S.hg.inc e| = ∑ h ∈ (S.nodeHalfEdges t).toFinset, S.teAdhLen[hEdge[h]]`
  -- `= S.nSize[t] - S.nDeg[t] = (hV.toSBD.torso t).size - deg t`!
  have hsum_eq : ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card =
      ((S.nodeHalfEdges t).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum := by
    have hinj : Set.InjOn (fun h => S.hTorsoE.getD h 0) (S.nodeHalfEdges t).toFinset := by
      intro h₁ hh₁ h₂ hh₂ heq
      rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
      exact hV.torsoEdge_inj ht_cap ht_act ht_deg hh₁ hh₂ heq
    have hset : (S.torsoHGraph t).edges = (S.nodeHalfEdges t).toFinset.image (fun h => S.hTorsoE.getD h 0) := by
      ext e; simp [SBDState.torsoHGraph, SBDState.torsoEdgeSet]
    rw [hset, Finset.sum_image (fun a ha b hb => hinj ha hb), ← List.sum_toFinset _ hdll.1.nodup]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [List.mem_toFinset] at hh
    have he_mem : S.hTorsoE.getD h 0 ∈ S.torsoEdgeSet t := List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
    rw [SBDState.torsoHGraph_inc_of_mem he_mem]
    exact hV.card_inc_eq_adhLen ht_deg hh
  have hsize_abs := hVA.nSize_eq_torso_size (x := ⟨t, ht_cap, ht_act⟩) ht_deg
  have hns := hV.node_size_eq ⟨t, ht_cap, ht_act⟩ ht_deg
  rw [hV.nDeg_eq_degree ⟨t, ht_cap, ht_act⟩] at hns
  unfold HGraph.size at hsize_abs
  rw [habs_card] at hsize_abs
  dsimp only at hsize_abs hns
  wr_omega

end MinorDecomp
