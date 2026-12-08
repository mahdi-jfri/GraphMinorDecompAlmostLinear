module

public import MinorDecomp.Lean.SBDReplaceWrap
import MinorDecomp.Wram.FastArithHook

/-!
# Gluing the five phases of node replacement (Korhonen, Lemma 8.5)

The program of Lemma 8.5 runs five phases, each with its own postcondition. This file proves
the pure facts that combine them:

* `sumDegRange_eq_sum_int` rewrites the cost of the last phase as a sum over the internal nodes
  of `𝒯_t`;
* `new_dll_length_eq_nDeg` shows that each new node gets exactly as many half-edges as its degree
  in `𝒯_t`;
* `isReplacedState_of_phases` combines the five postconditions into `IsReplacedState`, the
  summary of `𝒯 ◁ (t, 𝒯_t)` from which `isReplacedState_valid` gives validity.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Exact equality between `sumDegRange S4 S.nodeNext S4.nodeNext` and the sum of `St.nDeg[x] + 1`
over active internal nodes `x < St.nodeNext`. -/
lemma sumDegRange_eq_sum_int {S St S4 : SBDState}
    (hnn : S4.nodeNext = S.nodeNext + countIntNodes St St.nodeNext)
    (hdeg : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
      S4.nDeg.getD (S.nodeNext + countIntNodes St x) 0 = St.nDeg.getD x 0) :
    sumDegRange S4 S.nodeNext S4.nodeNext =
      ∑ x ∈ Finset.range St.nodeNext,
        if St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 then St.nDeg.getD x 0 + 1 else 0 := by
  unfold sumDegRange
  rw [hnn]
  wr_set Iset := (Finset.range St.nodeNext).filter fun x => St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun x _ => S.nodeNext + countIntNodes St x) ?_ ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_Ico]
    have hlt := countIntNodes_lt_of_int St hx.1 hx.2
    wr_omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter] at hx₁ hx₂
    exact countIntNodes_inj hx₁.2.1 hx₁.2.2 hx₂.2.1 hx₂.2.2 (by wr_omega)
  · intro z hz
    rw [Finset.mem_Ico] at hz
    obtain ⟨x, hx, ha, hl, hcx⟩ := exists_int_of_countIntNodes St St.nodeNext (z - S.nodeNext) (by wr_omega)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, ha, hl⟩, by wr_omega⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [hdeg x hx.1 hx.2.1 hx.2.2]

private lemma validSLL_weaken_rep {head : ℕ} {nxt : List ℕ} {c₁ c₂ : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt c₁ slots) (hle : c₁ ≤ c₂) : ValidSLL head nxt c₂ slots :=
  ⟨h.nodup, fun s hs => ⟨(h.bounds s hs).1, lt_of_lt_of_le (h.bounds s hs).2 hle⟩,
   h.head_eq, h.step, h.last_zero⟩

/-- Every active internal node `x` of `St` has its combined half-edge list `slots` after
`sbdRewireLeaves` of length equal to `St.nDeg[x]`. -/
lemma new_dll_length_eq_nDeg {G : HGraph ℕ ℕ} {S St : SBDState}
    (hV : S.Valid G) {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVt : St.Valid (S.torsoHGraph t))
    {x : ℕ} (hx : x < St.nodeNext) (ha : St.nActive.getD x 0 = 1) (hl : St.nIsLeaf.getD x 0 = 0)
    {slots : List ℕ} (hnd : slots.Nodup)
    (hiff : ∀ h, h ∈ slots ↔
      (∃ te < St.teNext, isIntTE St te ∧
        ((St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te)) ∨
         (St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te) + 1))) ∨
      (∃ l < St.nodeNext, isLeafNode St l ∧
        St.hNode.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0 = x ∧
        h = S.eToH.getD (St.nLeafEdge.getD l 0) 0)) :
    slots.length = St.nDeg.getD x 0 := by
  have hdllSt := hVt.node_dll x (lt_of_lt_of_le hx hVt.nodeNext_le) ha
  have hdll_t := hV.node_dll t ht_cap ht_act
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hleaf_to_hU : ∀ l < St.nodeNext, isLeafNode St l →
      let eU := St.nLeafEdge.getD l 0
      let hU := S.eToH.getD eU 0
      eU ∈ S.torsoEdgeSet t ∧ hU ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD hU 0 = eU := by
    intro l hl0 hlf
    have hl_cap : l < St.capN := lt_of_lt_of_le hl0 hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
    have he_mem : St.nLeafEdge.getD l 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ hld
    obtain ⟨h1, hh1, hh1e⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
    have ha1 := hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h1 hh1
    refine ⟨he_mem, ?_, ?_⟩
    · rw [← hh1e, ha1.2.1]; exact hh1
    · rw [← hh1e, ha1.2.1]
  rw [← hdllSt.2.1, ← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hdllSt.1.nodup]
  let f : ℕ → ℕ := fun hSt =>
    let te := St.hEdge.getD hSt 0
    if isIntTE St te then
      if hSt = 2 * te then 2 * (S.teNext + countIntEdges St te)
      else 2 * (S.teNext + countIntEdges St te) + 1
    else
      S.eToH.getD (St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD hSt 0) 0) 0) 0
  have mkLeaf : ∀ hSt ∈ St.nodeHalfEdges x, ¬ isIntTE St (St.hEdge.getD hSt 0) →
      isLeafNode St (St.hNode.getD (St.hOpp.getD hSt 0) 0) := by
    intro hSt hhSt hni
    have hact := (hdllSt.2.2.1 hSt).mp hhSt
    have hv := hVt.te_valid _ hact.1.1
    rcases hact.1.2 with c | c
    · have hx0 : St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 = x :=
        (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
      have hl1 : St.hNode.getD (St.hOpp.getD hSt 0) 0 = St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 := by
        rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.1]
      have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl1 ▸ hv.2.2.1) hVt.nodeNext_le, hl1 ▸ hv.2.2.2.1⟩).2
      dsimp only at h01
      have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD hSt 0) 0) 0 ≠ 0 := fun h0 =>
        hni ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hx0 ▸ hl, hl1 ▸ h0⟩
      exact ⟨hl1 ▸ hv.2.2.1, hl1 ▸ hv.2.2.2.1, by rcases h01 with h | h <;> wr_omega⟩
    · have hx1 : St.hNode.getD (2 * St.hEdge.getD hSt 0 + 1) 0 = x :=
        (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2
      have hl0 : St.hNode.getD (St.hOpp.getD hSt 0) 0 = St.hNode.getD (2 * St.hEdge.getD hSt 0) 0 := by
        rw [congrArg (fun k => St.hOpp.getD k 0) c, hv.2.2.2.2.2.2.1]
      have h01 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le (hl0 ▸ hv.1) hVt.nodeNext_le, hl0 ▸ hv.2.1⟩).2
      dsimp only at h01
      have hne0 : St.nIsLeaf.getD (St.hNode.getD (St.hOpp.getD hSt 0) 0) 0 ≠ 0 := fun h0 =>
        hni ⟨hact.1.1.1, hact.1.1.2.1, hact.1.1.2.2, hl0 ▸ h0, hx1 ▸ hl⟩
      exact ⟨hl0 ▸ hv.1, hl0 ▸ hv.2.1, by rcases h01 with h | h <;> wr_omega⟩
  refine (Finset.card_bij (fun hSt _ => f hSt) ?_ ?_ ?_).symm
  · intro hSt hhSt
    rw [List.mem_toFinset] at hhSt ⊢
    rw [hiff]
    have hact := (hdllSt.2.2.1 hSt).mp hhSt
    by_cases hint : isIntTE St (St.hEdge.getD hSt 0)
    · left; refine ⟨St.hEdge.getD hSt 0, hact.1.1.2.1, hint, ?_⟩
      dsimp only [f]; rw [ite_eq_left hint]
      rcases hact.1.2 with c | c
      · rw [ite_eq_left c]; left; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2, rfl⟩
      · rw [ite_eq_right (by wr_omega : hSt ≠ 2 * St.hEdge.getD hSt 0)]
        right; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hact.2, rfl⟩
    · right
      wr_set l := St.hNode.getD (St.hOpp.getD hSt 0) 0
      have hlf : isLeafNode St l := mkLeaf hSt hhSt hint
      have hlopp := leaf_opp_internal hVt hintEx hlf
      have hv := hVt.te_valid _ hact.1.1
      have hopp_eq : St.nEdgeHead.getD l 0 = St.hOpp.getD hSt 0 := by
        have hl_cap : l < St.capN := lt_of_lt_of_le hlf.1 hVt.nodeNext_le
        have hdllL := hVt.node_dll l hl_cap hlf.2.1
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
          rw [hdllL.2.1, hVt.nDeg_eq_degree ⟨l, hl_cap, hlf.2.1⟩]
          have hle1 := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
          have hpos : 1 ≤ St.activeTree.degree ⟨l, hl_cap, hlf.2.1⟩ := by
            rw [← hVt.nDeg_eq_degree ⟨l, hl_cap, hlf.2.1⟩, ← hdllL.2.1]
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
      refine ⟨l, hlf.1, hlf, by rw [hopp_eq, hopp_opp, hact.2], ?_⟩
      dsimp only [f]; rw [ite_eq_right hint]
  · intro h1 hh1 h2 hh2 heq
    rw [List.mem_toFinset] at hh1 hh2
    have ha1 := (hdllSt.2.2.1 h1).mp hh1; have ha2 := (hdllSt.2.2.1 h2).mp hh2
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
    · have hl2 := mkLeaf h2 hh2 hi2
      have hlt2 := (hdll_t.1.bounds _ (hleaf_to_hU _ hl2.1 hl2).2.1).2
      dsimp only [f] at heq; rw [ite_eq_left hi1, ite_eq_right hi2] at heq
      split_ifs at heq <;> wr_omega
    · have hl1 := mkLeaf h1 hh1 hi1
      have hlt1 := (hdll_t.1.bounds _ (hleaf_to_hU _ hl1.1 hl1).2.1).2
      dsimp only [f] at heq; rw [ite_eq_right hi1, ite_eq_left hi2] at heq
      split_ifs at heq <;> wr_omega
    · dsimp only [f] at heq; rw [ite_eq_right hi1, ite_eq_right hi2] at heq
      have hl1 := mkLeaf h1 hh1 hi1; have hl2 := mkLeaf h2 hh2 hi2
      have hu1 := hleaf_to_hU _ hl1.1 hl1; have hu2 := hleaf_to_hU _ hl2.1 hl2
      have he_eq : St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD h1 0) 0) 0 =
          St.nLeafEdge.getD (St.hNode.getD (St.hOpp.getD h2 0) 0) 0 := by rw [← hu1.2.2, heq, hu2.2.2]
      have hl_eq : St.hNode.getD (St.hOpp.getD h1 0) 0 = St.hNode.getD (St.hOpp.getD h2 0) 0 := by
        have hd1 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hl1.1 hVt.nodeNext_le, hl1.2.1⟩).1.mp hl1.2.2
        have hd2 := (hVt.leaf_flag ⟨_, lt_of_lt_of_le hl2.1 hVt.nodeNext_le, hl2.2.1⟩).1.mp hl2.2.2
        exact congrArg Subtype.val (hVt.leaf_inj _ _ hd1 hd2 he_eq)
      exact hdllSt.2.2.2 h1 hh1 h2 hh2 hl_eq
  · intro h hh
    rw [List.mem_toFinset, hiff] at hh
    rcases hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl0, hlf, hxv, rfl⟩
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
      have hm : hV ∈ St.nodeHalfEdges x := hxv ▸ hlopp.2.2.2.2.2.2.2.2.2.2.2.2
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

/-- Glue the 5 phase post-relations into `IsReplacedState S St S5 t nodeMap'`, together with
the exact `S5.hg` counter updates (used by Lemma 8.6's cumulative capacity invariant). -/
lemma isReplacedState_of_phases {G : HGraph ℕ ℕ} {L Lt : SBDLayout}
    {S St S1 S2 S3 S4 S5 : SBDState} {t : ℕ} {nodeMap0 nodeMap' qBuf0 : List ℕ}
    {initSlots : ℕ → List ℕ} {nodeSlots : ℕ → List ℕ}
    (hV : S.Valid G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hP1 : CopyVertsPost S St S1)
    (hP2 : CopyNodesPost S1 St S2 nodeMap0 nodeMap')
    (hP3 : CopyIntEdgesRel ⟨L, Lt, S2, St, S.torsoHGraph t, nodeMap', S.vNext⟩ St.teNext S3)
    (hP4 : RewireLeavesRel ⟨L, Lt, S3, St, S.torsoHGraph t, nodeMap', S.vNext, initSlots⟩ St.nodeNext S4)
    (hP5 : RecompParPost ⟨L, S4, t, S.nodeNext, qBuf0, nodeSlots⟩ S5)
    (hinit : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
      ∀ h, h ∈ initSlots x ↔ ∃ te < St.teNext, isIntTE St te ∧
        ((St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te)) ∨
         (St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (S.teNext + countIntEdges St te) + 1)))
    (hnslots : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
      ValidDLL (S4.nEdgeHead.getD (nodeMap'.getD x 0) 0) S4.hPrev S4.hNext (2 * S4.teNext)
        (nodeSlots (nodeMap'.getD x 0))) :
    IsReplacedState S St S5 t nodeMap' ∧
      S5.hg.edgeNext = S.hg.edgeNext + 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext ∧
      S5.hg.incNext = S.hg.incNext + 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext ∧
      S5.hg.numEdges = S.hg.numEdges + 2 * countIntEdges St St.teNext ∧
      S5.hg.totalInc ≤ S.hg.totalInc + 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext ∧
      (∀ lv < S.hg.capV, S5.hg.vDeg.getD lv 0 ≤
        S.hg.vDeg.getD lv 0 + 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) := by
  have hVt := hVAt.valid
  have ht_lt : t < S.nodeNext := hV.active_lt t ht_cap ht_act
  have h1 := hP1.eq_fields
  have h2 := hP2.eq_fields
  have hS1_nn : S1.nodeNext = S.nodeNext := by rw [h1]
  have hS1_te : S1.teNext = S.teNext := by rw [h1]
  have hS1_adh : S1.adhNext = S.adhNext := by rw [h1]
  have hS1_vn : S1.vNext = S.vNext + St.vNext := by rw [h1]
  have hS1_rt : S1.root = S.root := by rw [h1]
  have hS1_capN : S1.capN = S.capN := by rw [h1]
  have hS1_capTE : S1.capTE = S.capTE := by rw [h1]
  have hS1_capA : S1.capA = S.capA := by rw [h1]
  have hS1_capVG : S1.capVG = S.capVG := by rw [h1]
  have hS1_hg : S1.hg = S.hg := by rw [h1]
  have hS1_eToH : S1.eToH = S.eToH := by rw [h1]
  have hS1_nAct : S1.nActive = S.nActive := by rw [h1]
  have hS1_nLf : S1.nIsLeaf = S.nIsLeaf := by rw [h1]
  have hS1_nLE : S1.nLeafEdge = S.nLeafEdge := by rw [h1]
  have hS1_nDeg : S1.nDeg = S.nDeg := by rw [h1]
  have hS1_nSz : S1.nSize = S.nSize := by rw [h1]
  have hS1_nPar : S1.nParEdge = S.nParEdge := by rw [h1]
  have hS1_nHd : S1.nEdgeHead = S.nEdgeHead := by rw [h1]
  have hS1_teAct : S1.teActive = S.teActive := by rw [h1]
  have hS1_teAh : S1.teAdhHead = S.teAdhHead := by rw [h1]
  have hS1_teAl : S1.teAdhLen = S.teAdhLen := by rw [h1]
  have hS1_hN : S1.hNode = S.hNode := by rw [h1]
  have hS1_hO : S1.hOpp = S.hOpp := by rw [h1]
  have hS1_hE : S1.hEdge = S.hEdge := by rw [h1]
  have hS1_hP : S1.hPrev = S.hPrev := by rw [h1]
  have hS1_hNx : S1.hNext = S.hNext := by rw [h1]
  have hS1_hT : S1.hTorsoE = S.hTorsoE := by rw [h1]
  have hS1_aV : S1.aVert = S.aVert := by rw [h1]
  have hS1_aN : S1.aNext = S.aNext := by rw [h1]
  have hS2_nn : S2.nodeNext = S.nodeNext + countIntNodes St St.nodeNext := by rw [h2, hS1_nn]
  have hS2_te : S2.teNext = S.teNext := by rw [h2, hS1_te]
  have hS2_adh : S2.adhNext = S.adhNext := by rw [h2, hS1_adh]
  have hS2_vn : S2.vNext = S.vNext + St.vNext := by rw [h2, hS1_vn]
  have hS2_rt : S2.root = S.root := by rw [h2, hS1_rt]
  have hS2_capN : S2.capN = S.capN := by rw [h2, hS1_capN]
  have hS2_capTE : S2.capTE = S.capTE := by rw [h2, hS1_capTE]
  have hS2_capA : S2.capA = S.capA := by rw [h2, hS1_capA]
  have hS2_capVG : S2.capVG = S.capVG := by rw [h2, hS1_capVG]
  have hS2_hg : S2.hg = S.hg := by rw [h2, hS1_hg]
  have hS2_vg : S2.vGlob = S1.vGlob := by rw [h2]
  have hS2_eToH : S2.eToH = S.eToH := by rw [h2, hS1_eToH]
  have hS2_nLE : S2.nLeafEdge = S.nLeafEdge := by rw [h2, hS1_nLE]
  have hS2_teAct : S2.teActive = S.teActive := by rw [h2, hS1_teAct]
  have hS2_teAh : S2.teAdhHead = S.teAdhHead := by rw [h2, hS1_teAh]
  have hS2_teAl : S2.teAdhLen = S.teAdhLen := by rw [h2, hS1_teAl]
  have hS2_hN : S2.hNode = S.hNode := by rw [h2, hS1_hN]
  have hS2_hO : S2.hOpp = S.hOpp := by rw [h2, hS1_hO]
  have hS2_hE : S2.hEdge = S.hEdge := by rw [h2, hS1_hE]
  have hS2_hP : S2.hPrev = S.hPrev := by rw [h2, hS1_hP]
  have hS2_hNx : S2.hNext = S.hNext := by rw [h2, hS1_hNx]
  have hS2_hT : S2.hTorsoE = S.hTorsoE := by rw [h2, hS1_hT]
  have hS2_aV : S2.aVert = S.aVert := by rw [h2, hS1_aV]
  have hS2_aN : S2.aNext = S.aNext := by rw [h2, hS1_aN]
  have hS5_capVG : S5.capVG = S.capVG := by
    have h45 : S5.capVG = S4.capVG := by
      rw [← hP5.structV.len_gMark, hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hP4.structV.len_gMark]
    exact h45.trans (hP4.capVG_eq.trans (hP3.caps.2.2.2.1.trans hS2_capVG))
  have hS5_vg : S5.vGlob = S1.vGlob :=
    hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (hP4.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hP3.nodes_pres.2.2.2.2.2.2.1.trans hS2_vg))
  have hS5_nn : S5.nodeNext = S.nodeNext + countIntNodes St St.nodeNext :=
    hP5.hdr.1.trans (hP4.hdr.1.trans (hP3.hdr.1.trans hS2_nn))
  have hS5_te : S5.teNext = S.teNext + countIntEdges St St.teNext :=
    hP5.hdr.2.1.trans (hP4.hdr.2.1.trans (hP3.hdr.2.1.trans (by rw [hS2_te])))
  have hS5_adh : S5.adhNext = S.adhNext + sumIntEdgeAdh St St.teNext :=
    hP5.hdr.2.2.1.trans (hP4.hdr.2.2.1.trans (hP3.hdr.2.2.1.trans (by rw [hS2_adh])))
  have hS5_vn : S5.vNext = S.vNext + St.vNext :=
    hP5.hdr.2.2.2.1.trans (hP4.hdr.2.2.2.1.trans (hP3.hdr.2.2.2.1.trans hS2_vn))
  have hS3_e2H_old : ∀ e ∈ S.hg.toHGraph.edges, S3.eToH.getD e 0 = S.eToH.getD e 0 := by
    intro e he
    have := (hP3.old_hg_pres e (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp he).1)).2.2
    rwa [hS2_eToH] at this
  have hS5_hg : S5.hg = S4.hg := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS5_e2H : S5.eToH = S4.eToH := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS5_hN : S5.hNode = S4.hNode := hP5.unchanged.2.2.2.2.2.2.2.1
  have hS5_hO : S5.hOpp = S4.hOpp := hP5.unchanged.2.2.2.2.2.2.2.2.1
  have hS5_hE : S5.hEdge = S4.hEdge := hP5.unchanged.2.2.2.2.2.2.2.2.2.1
  have hS5_hP : S5.hPrev = S4.hPrev := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.1
  have hS5_hNx : S5.hNext = S4.hNext := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.1
  have hS5_hT : S5.hTorsoE = S4.hTorsoE := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS5_teAct : S5.teActive = S3.teActive := hP5.unchanged.2.2.2.2.1.trans hP4.unchanged.2.2.2.2.2.2.1
  have hS5_teAh : S5.teAdhHead = S3.teAdhHead := hP5.unchanged.2.2.2.2.2.1.trans hP4.unchanged.2.2.2.2.2.2.2.1
  have hS5_teAl : S5.teAdhLen = S3.teAdhLen := hP5.unchanged.2.2.2.2.2.2.1.trans hP4.unchanged.2.2.2.2.2.2.2.2.1
  have hS5_aV : S5.aVert = S3.aVert := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP4.unchanged.2.2.2.2.2.2.2.2.2.2.2.1
  have hS5_aN : S5.aNext = S3.aNext := hP5.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP4.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS4_hO : S4.hOpp = S3.hOpp := hP4.unchanged.2.2.2.2.2.2.2.2.2.1
  have hS4_hE : S4.hEdge = S3.hEdge := hP4.unchanged.2.2.2.2.2.2.2.2.2.2.1
  have hS4_nAct : S4.nActive = S2.nActive := hP4.unchanged.1.trans hP3.nodes_pres.1
  have hS4_nLf : S4.nIsLeaf = S2.nIsLeaf := hP4.unchanged.2.1.trans hP3.nodes_pres.2.1
  have hS4_nDeg : S4.nDeg = S2.nDeg := hP4.unchanged.2.2.1.trans hP3.nodes_pres.2.2.2.1
  have hS4_nSz : S4.nSize = S2.nSize := hP4.unchanged.2.2.2.1.trans hP3.nodes_pres.2.2.2.2.1
  have hS4_nLE : S4.nLeafEdge = S.nLeafEdge := hP4.unchanged.2.2.2.2.1.trans (hP3.nodes_pres.2.2.1.trans hS2_nLE)
  have hS4_nPar : S4.nParEdge = S2.nParEdge := hP4.unchanged.2.2.2.2.2.1.trans hP3.nodes_pres.2.2.2.2.2.1
  have hS4_rt : S4.root = S.root := hP4.hdr.2.2.2.2.trans (hP3.hdr.2.2.2.2.trans hS2_rt)
  have hleaf_eU_mem : ∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ∈ S.hg.toHGraph.edges := by
    intro l hl0 hlf
    have hl_cap : l < St.capN := lt_of_lt_of_le hl0 hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
    have he_mem : St.nLeafEdge.getD l 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ hld
    obtain ⟨h1, hh1, hh1e⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
    rw [← hh1e]; exact (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h1 hh1).1
  have hS3_e2H_leaf : ∀ l < St.nodeNext, isLeafNode St l →
      S3.eToH.getD (St.nLeafEdge.getD l 0) 0 = S.eToH.getD (St.nLeafEdge.getD l 0) 0 :=
    fun l hl hlf => hS3_e2H_old _ (hleaf_eU_mem l hl hlf)
  have hS4_nPar_old : ∀ y < S.nodeNext, S4.nParEdge.getD y 0 = S.nParEdge.getD y 0 := fun y hy => by
    rw [hS4_nPar]; exact (hP2.rel.pres_old y (hS1_nn.symm ▸ hy)).2.2.2.2.1.trans (by rw [hS1_nPar])
  refine ⟨⟨hP5.structV,
    ⟨hP5.caps.1.trans (hP4.caps.1.trans (hP3.caps.1.trans hS2_capN)),
     hP5.caps.2.1.trans (hP4.caps.2.1.trans (hP3.caps.2.1.trans hS2_capTE)),
     hP5.caps.2.2.1.trans (hP4.caps.2.2.1.trans (hP3.caps.2.2.1.trans hS2_capA)),
     hS5_capVG,
     hP5.caps.2.2.2.1.trans (hP4.caps.2.2.2.1.trans (hP3.caps.2.2.2.2.1.trans (by rw [hS2_hg]))),
     hP5.caps.2.2.2.2.1.trans (hP4.caps.2.2.2.2.1.trans (hP3.caps.2.2.2.2.2.1.trans (by rw [hS2_hg]))),
     hP5.caps.2.2.2.2.2.trans (hP4.caps.2.2.2.2.2.trans (hP3.caps.2.2.2.2.2.2.trans (by rw [hS2_hg])))⟩,
    hS5_nn, hS5_te, hS5_adh, hS5_vn,
    fun lv hlv => by rw [hS5_vg]; exact hP1.pres_old lv hlv,
    fun i hi => by rw [hS5_vg]; exact hP1.copied i hi,
    ⟨by rw [hP5.deact.1]; exact hg_getD_set_self (by rw [hP4.structV.len_nActive, hP4.caps.1, hP3.caps.1, hS2_capN]; exact ht_cap),
     by rw [hP5.deact.2]; exact hg_getD_set_self (by rw [hP4.structV.len_nEdgeHead, hP4.caps.1, hP3.caps.1, hS2_capN]; exact ht_cap)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [hS5_hg, hP4.hg_cnt.1, hP3.hg_cnt.1, hS2_hg],
    by rw [hS5_hg, hP4.hg_cnt.2.1, hP3.hg_cnt.2.1, hS2_hg],
    by rw [hS5_hg, hP4.hg_cnt.2.2.1, hP3.hg_cnt.2.2.1, hS2_hg],
    by rw [hS5_hg]; have h4t := hP4.hg_cnt.2.2.2.1; have h3t := hP3.hg_cnt.2.2.2.1; dsimp only at h4t h3t; rw [hS2_hg] at h3t; wr_omega,
    fun lv hlv => by
      rw [hS5_hg]
      have h4v := hP4.hg_cnt.2.2.2.2 lv (by rw [hP3.caps.2.2.2.2.1, hS2_hg]; exact hlv)
      have h3v := hP3.hg_cnt.2.2.2.2 lv (by rw [hS2_hg]; exact hlv)
      dsimp only at h4v h3v; rw [hS2_hg] at h3v; wr_omega⟩
  · -- `node_old`
    intro y hy hne
    have hy_cap : y < S.capN := lt_of_lt_of_le hy hV.nodeNext_le
    have hnot_nm : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 → y ≠ nodeMap'.getD x 0 := by
      intro x hx hA hL heq
      have hc := (hP2.rel.copied x hx hA hL).1; dsimp only at hc; rw [hS1_nn] at hc; wr_omega
    have h2o := hP2.rel.pres_old y (hS1_nn.symm ▸ hy)
    refine ⟨by rw [hP5.deact.1, hg_getD_set_ne hne.symm, hS4_nAct, h2o.1, hS1_nAct],
      by rw [hP5.unchanged.1, hS4_nLf, h2o.2.1, hS1_nLf],
      by rw [hP5.unchanged.2.1, hS4_nLE],
      by rw [hP5.unchanged.2.2.1, hS4_nDeg, h2o.2.2.1, hS1_nDeg],
      by rw [hP5.unchanged.2.2.2.1, hS4_nSz, h2o.2.2.2.1, hS1_nSz],
      by rw [hP5.par_other y hy, hS4_nPar_old y hy],
      by rw [hP5.deact.2, hg_getD_set_ne hne.symm,
             hP4.dll_other y (by rw [hP3.caps.1, hS2_capN]; exact hy_cap) hnot_nm,
             hP3.old_dll_pres y (by rw [hS2_capN]; exact hy_cap) hnot_nm, h2o.2.2.2.2.2, hS1_nHd]⟩
  · -- `node_hi`
    intro y hy1 hy2
    rw [hS5_nn] at hy1
    rw [hP5.deact.1, hg_getD_set_ne (by wr_omega : t ≠ y), hS4_nAct]
    exact (hP2.rel.pres_hi y (by rw [hS1_nn]; exact hy1) (by rw [hS1_capN]; exact hy2)).trans (by rw [hS1_nAct])
  · -- `node_new`
    intro x hx hA hL
    have hc := hP2.rel.copied x hx hA hL; rw [hS1_nn] at hc
    refine ⟨hc.1,
      by rw [hP5.deact.1, hg_getD_set_ne (by wr_omega : t ≠ S.nodeNext + countIntNodes St x), hS4_nAct]; exact hc.2.1,
      by rw [hP5.unchanged.1, hS4_nLf]; exact hc.2.2.1,
      by rw [hP5.unchanged.2.2.1, hS4_nDeg]; exact hc.2.2.2.1,
      by rw [hP5.unchanged.2.2.2.1, hS4_nSz]; exact hc.2.2.2.2.1⟩
  · -- `te_old`
    intro te hte
    have ho := hP3.old_te_pres te (hS2_te.symm ▸ hte)
    refine ⟨by rw [hS5_teAct, ho.1, hS2_teAct],
      by rw [hS5_teAh, ho.2.1, hS2_teAh],
      by rw [hS5_teAl, ho.2.2.1, hS2_teAl],
      by rw [hS5_hO, hS4_hO, ho.2.2.2.2.2.1, hS2_hO],
      by rw [hS5_hO, hS4_hO, ho.2.2.2.2.2.2.1, hS2_hO],
      by rw [hS5_hE, hS4_hE, ho.2.2.2.2.2.2.2.1, hS2_hE],
      by rw [hS5_hE, hS4_hE, ho.2.2.2.2.2.2.2.2.1, hS2_hE]⟩
  · -- `adh_old`
    intro s hs
    have ho := hP3.old_adh_pres s (hS2_adh.symm ▸ hs)
    exact ⟨by rw [hS5_aV, ho.1, hS2_aV], by rw [hS5_aN, ho.2, hS2_aN]⟩
  · -- `te_new`
    intro te hte hint
    have hct := hP3.copied_te te hte hint
    dsimp only at hct
    rw [hS2_te, hS2_hg] at hct
    wr_set te' := S.teNext + countIntEdges St te
    wr_set he0' := S.hg.edgeNext + 2 * countIntEdges St te
    wr_set he1' := he0' + 1
    have hno_l0 : ∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ≠ he0' := fun l hl hlf heq => by
      have hm := (hV.hg_valid.mem_edges_iff.mp (hleaf_eU_mem l hl hlf)).1; wr_omega
    have hno_l1 : ∀ l < St.nodeNext, isLeafNode St l → St.nLeafEdge.getD l 0 ≠ he1' := fun l hl hlf heq => by
      have hm := (hV.hg_valid.mem_edges_iff.mp (hleaf_eU_mem l hl hlf)).1; wr_omega
    have hno_h0 : ∀ l < St.nodeNext, isLeafNode St l → S3.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ 2 * te' := fun l hl hlf heq => by
      rw [hS3_e2H_leaf l hl hlf] at heq
      have hdll_t := hV.node_dll t ht_cap ht_act
      have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
      have he_mem := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ ((hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2)
      obtain ⟨h1, hh1, hh1e⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
      have ha1 := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h1 hh1).2.1
      have hbd := (hdll_t.1.bounds h1 hh1).2
      rw [← hh1e, ha1] at heq; wr_omega
    have hno_h1 : ∀ l < St.nodeNext, isLeafNode St l → S3.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ 2 * te' + 1 := fun l hl hlf heq => by
      rw [hS3_e2H_leaf l hl hlf] at heq
      have hdll_t := hV.node_dll t ht_cap ht_act
      have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
      have he_mem := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ ((hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2)
      obtain ⟨h1, hh1, hh1e⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
      have ha1 := (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h1 hh1).2.1
      have hbd := (hdll_t.1.bounds h1 hh1).2
      rw [← hh1e, ha1] at heq; wr_omega
    have hp0 := hP4.other_half_pres (2 * te') hno_h0
    have hp1 := hP4.other_half_pres (2 * te' + 1) hno_h1
    have he0_p := hP4.old_hg_pres he0' hct.2.2.2.2.2.2.2.2.2.1 hno_l0
    have he1_p := hP4.old_hg_pres he1' hct.2.2.2.2.2.2.2.2.2.2.1 hno_l1
    refine ⟨by rw [hS5_teAct]; exact hct.1,
      by rw [hS5_hN, hp0.2]; exact hct.2.1,
      by rw [hS5_hN, hp1.2]; exact hct.2.2.1,
      by rw [hS5_hO, hS4_hO]; exact hct.2.2.2.1,
      by rw [hS5_hO, hS4_hO]; exact hct.2.2.2.2.1,
      by rw [hS5_hE, hS4_hE]; exact hct.2.2.2.2.2.1,
      by rw [hS5_hE, hS4_hE]; exact hct.2.2.2.2.2.2.1,
      by rw [hS5_teAl]; exact hct.2.2.2.2.2.2.2.1,
      ?_, by rw [hS5_hg]; exact he0_p.1, by rw [hS5_hg]; exact he1_p.1,
      by rw [hS5_hT, hp0.1]; exact hct.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hS5_hT, hp1.1]; exact hct.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hS5_e2H, he0_p.2.2]; exact hct.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hS5_e2H, he1_p.2.2]; exact hct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hS5_hg, he0_p.2.1]; exact hct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hS5_hg, he1_p.2.1]; exact hct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · obtain ⟨dstSlots, hsll, hlen, hmap⟩ := hct.2.2.2.2.2.2.2.2.1
      refine ⟨dstSlots, by rw [hS5_teAh, hS5_aN, hP5.hdr.2.2.1, hP4.hdr.2.2.1]; exact hsll, hlen, ?_⟩
      rw [hS5_aV, hmap]
      congr 1; refine List.map_congr_left fun s hs => ?_
      rw [hS2_vg]
      have hmem : St.aVert.getD s 0 ∈ ((St.teAdhSlots te).map (fun a => St.aVert.getD a 0)).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [hVAt.adh_eq te ⟨hint.1, hint.2.1, hint.2.2.1⟩] at hmem
      have hvt_m : St.aVert.getD s 0 ∈ S.torsoVertSet t := by
        rw [← SBDState.torsoHGraph_verts]
        obtain ⟨e, _, heG, hve⟩ := (HGraph.mem_bd.mp hmem).1
        exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
      obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hvt_m
      obtain ⟨h1, hh1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact hP1.pres_old _ (hV.arena_verts_lt _ (hV.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h1 hh1).1 _ hve).1
  · -- `rewired_leaf`
    intro l hl hlf
    have hrw := hP4.rewired_leaf l hl hlf
    dsimp only at hrw
    rw [hS3_e2H_leaf l hl hlf, hP3.hg_cnt.1, hS2_hg] at hrw
    exact ⟨by rw [hS5_hg]; exact hrw.1, by rw [hS5_hg]; exact hrw.2.1,
      by rw [hS5_hT]; exact hrw.2.2.1, by rw [hS5_e2H]; exact hrw.2.2.2.1,
      by rw [hS5_hN]; exact hrw.2.2.2.2⟩
  · -- `old_half_pres`
    intro h hh hno
    have hno3 : ∀ l < St.nodeNext, isLeafNode St l → S3.eToH.getD (St.nLeafEdge.getD l 0) 0 ≠ h :=
      fun l hl hlf => by rw [hS3_e2H_leaf l hl hlf]; exact hno l hl hlf
    have hno_init : ∀ x < St.nodeNext, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 → h ∉ initSlots x := by
      intro x hx hA hL hm
      obtain ⟨te, _, _, hor⟩ := (hinit x hx hA hL h).mp hm
      rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> wr_omega
    have hp4_1 := hP4.other_half_pres h hno3
    have hp4_2 := hP4.hpn_other h hno_init hno3
    have hp3_pn := hP3.old_hpn_pres h (by rw [hS2_te]; exact hh)
    have hte_lt : h / 2 < S2.teNext := by rw [hS2_te]; wr_omega
    have hp3_te := hP3.old_te_pres (h / 2) hte_lt
    have hpar : h = 2 * (h / 2) ∨ h = 2 * (h / 2) + 1 := by wr_omega
    refine ⟨?_, ?_, by rw [hS5_hP, hp4_2.1, hp3_pn.1, hS2_hP], by rw [hS5_hNx, hp4_2.2, hp3_pn.2, hS2_hNx]⟩
    · rw [hS5_hN, hp4_1.2]
      rcases hpar with c | c <;> rw [c]
      · exact hp3_te.2.2.2.1.trans (by rw [hS2_hN])
      · exact hp3_te.2.2.2.2.1.trans (by rw [hS2_hN])
    · rw [hS5_hT, hp4_1.1]
      rcases hpar with c | c <;> rw [c]
      · exact hp3_te.2.2.2.2.2.2.2.2.2.1.trans (by rw [hS2_hT])
      · exact hp3_te.2.2.2.2.2.2.2.2.2.2.trans (by rw [hS2_hT])
  · -- `old_hg_pres`
    intro e he hno
    have hp3 := hP3.old_hg_pres e (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp he).1)
    have hp4 := hP4.old_hg_pres e (hp3.1.mpr (hS2_hg.symm ▸ he)) hno
    exact ⟨by rw [hS5_hg]; exact hp4.1,
      by rw [hS5_hg, hp4.2.1, hp3.2.1, hS2_hg],
      by rw [hS5_e2H, hp4.2.2, hp3.2.2, hS2_eToH]⟩
  · -- `hg_edges_cover`
    intro e he
    rw [hS5_hg] at he
    rcases hP4.new_hg_edges e he with ⟨he3, hno⟩ | ⟨l, hl, hlf, rfl⟩
    · rcases hP3.new_hg_edges e he3 with he2 | ⟨te, hte, hint, hor⟩
      · left; exact ⟨hS2_hg ▸ he2, hno⟩
      · right; left; rw [hS2_hg] at hor; exact ⟨te, hte, hint, hor⟩
    · right; right; rw [hP3.hg_cnt.1, hS2_hg]; exact ⟨l, hl, hlf, rfl⟩
  · -- `new_dll`
    intro x hx hA hL
    obtain ⟨slots, hdll, hiff⟩ := hP4.dll_new x hx hA hL
    have hnm_ge : S.nodeNext ≤ nodeMap'.getD x 0 := by
      have hc := (hP2.rel.copied x hx hA hL).1; dsimp only at hc; rw [hS1_nn] at hc; wr_omega
    refine ⟨slots, ?_, ?_⟩
    · rw [hP5.deact.2, hg_getD_set_ne (by wr_omega : t ≠ nodeMap'.getD x 0), hS5_hP, hS5_hNx, hP5.hdr.2.1]
      exact hdll
    · intro h; rw [hiff h, hinit x hx hA hL h]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨l, hl, hlf, hxv, rfl⟩; exact ⟨l, hl, hlf, hxv, hS3_e2H_leaf l hl hlf⟩
      · rintro ⟨l, hl, hlf, hxv, rfl⟩; exact ⟨l, hl, hlf, hxv, (hS3_e2H_leaf l hl hlf).symm⟩
  · -- `root_and_par`
    have hr := hP5.hdr.2.2.2.2
    have hpr := hP5.par_root
    have hrr : recompRoot ⟨L, S4, t, S.nodeNext, qBuf0, nodeSlots⟩ =
        if S.root = t then S.nodeNext else
          let pTe := S.nParEdge.getD t 0
          if S.nodeNext ≤ S5.hNode.getD (2 * pTe) 0 then S5.hNode.getD (2 * pTe) 0
          else S5.hNode.getD (2 * pTe + 1) 0 := by
      unfold recompRoot; dsimp only; rw [hS4_rt, hS4_nPar_old t ht_lt, hS5_hN]
    rw [hS4_rt, hrr] at hr
    rw [hS4_rt, hS4_nPar_old t ht_lt, hrr] at hpr
    obtain ⟨visited, hndV, hlenV, hhdV, hrngV, hclV, hparV⟩ := hP5.bfs_order
    rw [hrr] at hhdV
    refine ⟨hr, hpr, visited, hndV, hlenV, hhdV, fun z hz => by rw [hP5.hdr.1]; exact hrngV z hz, ?_, ?_⟩
    · intro z hz x hx hA hL hnm_z h hh
      have hnm_ge : S.nodeNext ≤ z := (hrngV z hz).1
      have hdll4 := hnslots x hx hA hL
      rw [hnm_z] at hdll4
      have hdll5 : ValidDLL (S5.nEdgeHead.getD z 0) S5.hPrev S5.hNext (2 * S5.teNext) (nodeSlots z) := by
        rw [hP5.deact.2, hg_getD_set_ne (by wr_omega : t ≠ z), hS5_hP, hS5_hNx, hP5.hdr.2.1]; exact hdll4
      have hslot_eq : S5.nodeHalfEdges z = nodeSlots z :=
        (slotWalk_eq_of_validSLL (validSLL_weaken_rep hdll5.toValidSLL (by have := hP5.structV.teNext_le; wr_omega)) (le_refl _)).symm
      rw [hslot_eq] at hh
      rw [hS5_hN, hS5_hO]
      exact hclV z hz h hh
    · intro i hi hi1
      obtain ⟨h1, h2, j, hj, h, hh, hed, hop⟩ := hparV i hi hi1
      have hzj := hrngV _ (List.getElem_mem (Nat.lt_trans hj hi))
      dsimp only at hzj
      have hcnt : visited[j]'(Nat.lt_trans hj hi) - S.nodeNext < countIntNodes St St.nodeNext := by
        have := hS5_nn; rw [hP5.hdr.1] at this; dsimp only at this; wr_omega
      obtain ⟨x0, hx0, ha0, hl0, hcx0⟩ := exists_int_of_countIntNodes St St.nodeNext _ hcnt
      have hnm_x0 : nodeMap'.getD x0 0 = visited[j]'(Nat.lt_trans hj hi) := by
        have hc := (hP2.rel.copied x0 hx0 ha0 hl0).1; dsimp only at hc; rw [hS1_nn] at hc; wr_omega
      have hdll4 := hnslots x0 hx0 ha0 hl0
      rw [hnm_x0] at hdll4
      have hdll5 : ValidDLL (S5.nEdgeHead.getD (visited[j]'(Nat.lt_trans hj hi)) 0)
          S5.hPrev S5.hNext (2 * S5.teNext) (nodeSlots (visited[j]'(Nat.lt_trans hj hi))) := by
        rw [hP5.deact.2, hg_getD_set_ne (by wr_omega : t ≠ visited[j]'(Nat.lt_trans hj hi)),
            hS5_hP, hS5_hNx, hP5.hdr.2.1]
        exact hdll4
      have hslot_eq : S5.nodeHalfEdges (visited[j]'(Nat.lt_trans hj hi)) = nodeSlots (visited[j]'(Nat.lt_trans hj hi)) :=
        (slotWalk_eq_of_validSLL (validSLL_weaken_rep hdll5.toValidSLL (by have := hP5.structV.teNext_le; wr_omega)) (le_refl _)).symm
      refine ⟨h1, by rw [hP5.hdr.2.1]; exact h2, j, hj, h, by rw [hslot_eq]; exact hh,
        by rw [hS5_hE]; exact hed, by rw [hS5_hN, hS5_hO]; exact hop⟩


end MinorDecomp
