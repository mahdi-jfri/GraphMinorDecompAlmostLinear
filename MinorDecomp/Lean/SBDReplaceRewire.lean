module

public import MinorDecomp.Lean.SBDReplaceSteps
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf-rewiring and subtree parent-reorientation phases for Korhonen, Lemma 8.5

This file implements and verifies the final two Word-RAM phases of `sbdReplaceNode`
(Korhonen, Lemma 8.5, `lem:superb_impl_breakbydecomp`):

1. `sbdRewireOneLeaf` & `sbdRewireLeaves`: for every active leaf `lf` of `St` (whose leaf edge
   `eU = St.nLeafEdge[lf]` is an arena hyperedge of `torso(t)` with half-edge `hU = S.eToH[eU]`
   on `t`), copy the opposite half-edge's torso hyperedge `heV = St.hTorsoE[St.hOpp[St.nEdgeHead[lf]]]`
   shifted by `+ vOff` into `S.hg`, update `S.hTorsoE[hU] := heNew` and `S.eToH[heNew] := hU`,
   delete `eU` from `S.hg`, and link `hU` onto `nodeMap[v]`, in time
   `O(St.nodeNext + sumLeafInc S0 St St.nodeNext + 1)`.
2. `sbdRecomputeSubtreePar`: deactivate `t`, determine the new subtree root `rNew` (updating
   `root` if `t = root`, or orienting `nParEdge[rNew] := nParEdge[t]` otherwise), and run BFS over
   `[nodeNext0, nodeNext1)` in `qBuf` to set `nParEdge` on every newly copied internal node, in
   time `O(∑_{x ∈ [nodeNext0, nodeNext1)} (nDeg[x] + 1) + 1)`.

The proof of `sbdRewireOneLeaf_meets` is in `SBDReplaceRewireLeaf.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure helpers for leaf counts, leaf incidence sums, and `HGState.delEdge` -/

/-- Whether `lf` is an active leaf node in `St`. -/
def isLeafNode (St : SBDState) (lf : ℕ) : Prop :=
  lf < St.nodeNext ∧ St.nActive.getD lf 0 = 1 ∧ St.nIsLeaf.getD lf 0 = 1

/-- Sum of source incidence counts `|inc_S(e_u)|` over active leaves `< k` of `St`. -/
def sumLeafSrcInc (S St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumLeafSrcInc S St k +
      if St.nActive.getD k 0 = 1 ∧ St.nIsLeaf.getD k 0 = 1 then
        (S.hg.toHGraph.inc (St.nLeafEdge.getD k 0)).card
      else 0

/-- Sum of destination incidence counts `|inc_St(he_v)|` over active leaves `< k` of `St`. -/
def sumLeafDstInc (St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumLeafDstInc St k +
      if St.nActive.getD k 0 = 1 ∧ St.nIsLeaf.getD k 0 = 1 then
        let hV := St.hOpp.getD (St.nEdgeHead.getD k 0) 0
        (St.hg.toHGraph.inc (St.hTorsoE.getD hV 0)).card
      else 0

lemma sumLeafDstInc_mono (St : SBDState) {a b : ℕ} (hab : a ≤ b) :
    sumLeafDstInc St a ≤ sumLeafDstInc St b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [sumLeafDstInc]; split_ifs <;> wr_omega

lemma countLeaves_lt (St : SBDState) {a b : ℕ} (hab : a < b)
    (ha : St.nActive.getD a 0 = 1 ∧ St.nIsLeaf.getD a 0 = 1) :
    countLeaves St a < countLeaves St b := by
  have h1 : countLeaves St (a + 1) = countLeaves St a + 1 := by
    rw [countLeaves, ite_eq_left ha]
  have h2 := countLeaves_mono St (show a + 1 ≤ b by wr_omega)
  wr_omega

private lemma sbd_list_5_rew (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma validDLL_of_eq_rew {head : ℕ} {p1 n1 p2 n2 : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidDLL head p1 n1 cap slots)
    (heq : ∀ s ∈ slots, p2.getD s 0 = p1.getD s 0 ∧ n2.getD s 0 = n1.getD s 0) :
    ValidDLL head p2 n2 cap slots :=
  ⟨⟨h.nodup, h.bounds, h.head_eq,
    fun j hj => by rw [(heq _ (List.getElem_mem (by wr_omega))).2]; exact h.step j hj,
    fun hne => by rw [(heq _ (List.getLast_mem hne)).2]; exact h.last_zero hne⟩,
   fun hne => by rw [(heq _ (List.head_mem hne)).1]; exact h.first_prv hne,
   fun j hj => by rw [(heq _ (List.getElem_mem hj)).1]; exact h.step_prv j hj⟩

/-- In a valid SBD store `St` that has at least one active internal node, every active leaf `lf`
has degree `1`, a unique incident half-edge `hL = St.nEdgeHead[lf]`, and opposite half-edge
`hV = St.hOpp[hL]` lying on an active internal node `v` with an active arena hyperedge `heV`. -/
lemma leaf_opp_internal {St : SBDState} {G_t : HGraph ℕ ℕ} (hVt : St.Valid G_t)
    (hintEx : ∃ x < St.nodeNext, St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0)
    {lf : ℕ} (hlf : isLeafNode St lf) :
    let hL := St.nEdgeHead.getD lf 0
    let hV := St.hOpp.getD hL 0
    let v := St.hNode.getD hV 0
    1 ≤ hL ∧ hL < 2 * St.teNext ∧ 1 ≤ hV ∧ hV < 2 * St.teNext ∧
    St.hNode.getD hL 0 = lf ∧ St.hOpp.getD hV 0 = hL ∧
    St.hEdge.getD hL 0 = St.hEdge.getD hV 0 ∧
    St.isActiveTE (St.hEdge.getD hL 0) ∧
    v < St.nodeNext ∧ St.nActive.getD v 0 = 1 ∧ St.nIsLeaf.getD v 0 = 0 ∧
    St.hTorsoE.getD hV 0 ∈ St.hg.toHGraph.edges ∧
    hV ∈ St.nodeHalfEdges v := by
  have hlf_cap : lf < St.capN := lt_of_lt_of_le hlf.1 hVt.nodeNext_le
  obtain ⟨x0, hx0_lt, hx0_act, hx0_int⟩ := hintEx
  have hx0_cap : x0 < St.capN := lt_of_lt_of_le hx0_lt hVt.nodeNext_le
  have hne_lx : (⟨lf, hlf_cap, hlf.2.1⟩ : St.ActiveNode) ≠ ⟨x0, hx0_cap, hx0_act⟩ := by
    intro heq; have hv : lf = x0 := congrArg Subtype.val heq
    have := hlf.2.2; rw [hv] at this; wr_omega
  have hT := hVt.isTree
  obtain ⟨p, _, _⟩ := hT.existsUnique_path ⟨lf, hlf_cap, hlf.2.1⟩ ⟨x0, hx0_cap, hx0_act⟩
  have hdeg_pos : 1 ≤ St.activeTree.degree ⟨lf, hlf_cap, hlf.2.1⟩ := by
    cases p with
    | nil => exact (hne_lx rfl).elim
    | @cons _ w _ hlw _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset ..).mpr hlw⟩
  have hdeg_le1 : St.activeTree.degree ⟨lf, hlf_cap, hlf.2.1⟩ ≤ 1 :=
    (hVt.leaf_flag ⟨lf, hlf_cap, hlf.2.1⟩).1.mp hlf.2.2
  have hdeg1 : St.activeTree.degree ⟨lf, hlf_cap, hlf.2.1⟩ = 1 := by wr_omega
  have hdll := hVt.node_dll lf hlf_cap hlf.2.1
  have hlen1 : (St.nodeHalfEdges lf).length = 1 := by
    obtain ⟨w, hw_adj⟩ : ∃ w, St.activeTree.Adj ⟨lf, hlf_cap, hlf.2.1⟩ w := by
      have hpos : 0 < (St.activeTree.neighborFinset ⟨lf, hlf_cap, hlf.2.1⟩).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; wr_omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (SimpleGraph.mem_neighborFinset ..).mp hw⟩
    obtain ⟨_, te0, hte0_act, hte0_ep⟩ := hw_adj
    have hte0_v := hVt.te_valid te0 hte0_act
    wr_set h0 := if St.hNode.getD (2 * te0) 0 = lf then 2 * te0 else 2 * te0 + 1
    have hh0_mem : h0 ∈ St.nodeHalfEdges lf := by
      refine (hdll.2.2.1 h0).mpr ?_
      rcases hte0_ep with ⟨h1, _⟩ | ⟨_, h2⟩
      · dsimp only [h0]; rw [ite_eq_left h1]
        exact ⟨⟨hte0_v.2.2.2.2.2.2.2.1.symm ▸ hte0_act, Or.inl (by rw [hte0_v.2.2.2.2.2.2.2.1])⟩, h1⟩
      · have hne0 : St.hNode.getD (2 * te0) 0 ≠ lf := fun heq => hte0_v.2.2.2.2.1 (heq.trans h2.symm)
        dsimp only [h0]; rw [ite_eq_right hne0]
        exact ⟨⟨hte0_v.2.2.2.2.2.2.2.2.symm ▸ hte0_act, Or.inr (by rw [hte0_v.2.2.2.2.2.2.2.2])⟩, h2⟩
    have hh0_opp : St.hNode.getD (St.hOpp.getD h0 0) 0 = w.1 := by
      rcases hte0_ep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only [h0]; rw [ite_eq_left h1, hte0_v.2.2.2.2.2.1, h2]
      · have hne0 : St.hNode.getD (2 * te0) 0 ≠ lf := fun heq => hte0_v.2.2.2.2.1 (heq.trans h2.symm)
        dsimp only [h0]; rw [ite_eq_right hne0, hte0_v.2.2.2.2.2.2.1, h1]
    have hsub_eq : ∀ h ∈ St.nodeHalfEdges lf, h = h0 := by
      intro h hh
      have ⟨⟨ha, h2⟩, hnd⟩ := (hdll.2.2.1 h).mp hh
      wr_set te := St.hEdge.getD h 0
      have hv := hVt.te_valid te ha
      have hnbr : ∃ w' : St.ActiveNode, St.activeTree.Adj ⟨lf, hlf_cap, hlf.2.1⟩ w' ∧
          St.hNode.getD (St.hOpp.getD h 0) 0 = w'.1 := by
        rcases h2 with h2 | h2
        · have hnd' : St.hNode.getD (2 * te) 0 = lf :=
            (congrArg (fun k => St.hNode.getD k 0) h2).symm.trans hnd
          refine ⟨⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩, ?_,
            (congrArg (fun k => St.hNode.getD (St.hOpp.getD k 0) 0) h2).trans
              (congrArg (fun k => St.hNode.getD k 0) hv.2.2.2.2.2.1)⟩
          exact ⟨fun heq => hv.2.2.2.2.1 (hnd'.trans (congrArg Subtype.val heq)), te, ha, Or.inl ⟨hnd', rfl⟩⟩
        · have hnd' : St.hNode.getD (2 * te + 1) 0 = lf :=
            (congrArg (fun k => St.hNode.getD k 0) h2).symm.trans hnd
          refine ⟨⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩, ?_,
            (congrArg (fun k => St.hNode.getD (St.hOpp.getD k 0) 0) h2).trans
              (congrArg (fun k => St.hNode.getD k 0) hv.2.2.2.2.2.2.1)⟩
          exact ⟨fun heq => hv.2.2.2.2.1 ((congrArg Subtype.val heq).symm.trans hnd'.symm), te, ha, Or.inr ⟨rfl, hnd'⟩⟩
      obtain ⟨w', hw'_adj, hw'_opp⟩ := hnbr
      have hww' : w' = w := by
        by_contra hne
        have h2c : 2 ≤ (St.activeTree.neighborFinset ⟨lf, hlf_cap, hlf.2.1⟩).card :=
          Finset.one_lt_card.mpr ⟨w', (SimpleGraph.mem_neighborFinset ..).mpr hw'_adj,
            w, (SimpleGraph.mem_neighborFinset ..).mpr ⟨‹_›, te0, hte0_act, hte0_ep⟩, hne⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2c; wr_omega
      subst hww'
      exact hdll.2.2.2 h hh h0 hh0_mem (hw'_opp.trans hh0_opp.symm)
    cases hsl : St.nodeHalfEdges lf with
    | nil => rw [hsl] at hh0_mem; simp at hh0_mem
    | cons a bs =>
      cases bs with
      | nil => rfl
      | cons b cs =>
        have ha := hsub_eq a (by rw [hsl]; simp)
        have hb := hsub_eq b (by rw [hsl]; simp)
        have hnd := hdll.1.nodup; rw [hsl, List.nodup_cons] at hnd
        exact (hnd.1 (by simp [ha.trans hb.symm])).elim
  cases hsl : St.nodeHalfEdges lf with
  | nil => rw [hsl] at hlen1; simp at hlen1
  | cons hL rest =>
    rw [hsl] at hlen1; simp only [List.length_cons, Nat.add_eq_right] at hlen1
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero hlen1
    subst hrest
    have hhL_eq : St.nEdgeHead.getD lf 0 = hL := by
      have := hdll.1.head_eq; rw [hsl] at this; exact this
    have hhL_mem : hL ∈ St.nodeHalfEdges lf := by rw [hsl]; exact List.mem_cons_self ..
    have ⟨⟨hte_act, hhL_eq2⟩, hhL_node⟩ := (hdll.2.2.1 hL).mp hhL_mem
    have hte_v := hVt.te_valid (St.hEdge.getD hL 0) hte_act
    wr_set te := St.hEdge.getD hL 0
    have hcases : (hL = 2 * te ∧ St.hOpp.getD hL 0 = 2 * te + 1) ∨
        (hL = 2 * te + 1 ∧ St.hOpp.getD hL 0 = 2 * te) := by
      rcases hhL_eq2 with h | h
      · left; exact ⟨h, by rw [h]; exact hte_v.2.2.2.2.2.1⟩
      · right; exact ⟨h, by rw [h]; exact hte_v.2.2.2.2.2.2.1⟩
    wr_set hV := St.hOpp.getD hL 0
    wr_set v := St.hNode.getD hV 0
    have hhL_b : 1 ≤ hL ∧ hL < 2 * St.teNext := by
      have := hte_act.1; have := hte_act.2.1
      rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
    have hhV_b : 1 ≤ hV ∧ hV < 2 * St.teNext := by
      have := hte_act.1; have := hte_act.2.1
      rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
    have hhV_opp : St.hOpp.getD hV 0 = hL := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, h1]; exact hte_v.2.2.2.2.2.2.1
      · rw [h2, h1]; exact hte_v.2.2.2.2.2.1
    have hhV_edge : St.hEdge.getD hV 0 = te := by
      rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact hte_v.2.2.2.2.2.2.2.2
      · rw [h2]; exact hte_v.2.2.2.2.2.2.2.1
    have hv_b : v < St.nodeNext ∧ St.nActive.getD v 0 = 1 := by
      rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩
      · dsimp only [v]; rw [h2]; exact ⟨hte_v.2.2.1, hte_v.2.2.2.1⟩
      · dsimp only [v]; rw [h2]; exact ⟨hte_v.1, hte_v.2.1⟩
    have hv_cap : v < St.capN := lt_of_lt_of_le hv_b.1 hVt.nodeNext_le
    have hhV_mem : hV ∈ St.nodeHalfEdges v := by
      refine ((hVt.node_dll v hv_cap hv_b.2).2.2.1 hV).mpr ⟨⟨hhV_edge.symm ▸ hte_act, ?_⟩, rfl⟩
      rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (by rw [hhV_edge]; exact h2)
      · exact Or.inl (by rw [hhV_edge]; exact h2)
    have hlf_ne_v : (⟨lf, hlf_cap, hlf.2.1⟩ : St.ActiveNode) ≠ ⟨v, hv_cap, hv_b.2⟩ := by
      intro heq
      have hlv : lf = v := congrArg Subtype.val heq
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hte_v.2.2.2.2.1 ((h1 ▸ hhL_node).trans (hlv.trans (by dsimp only [v]; rw [h2])))
      · exact hte_v.2.2.2.2.1 ((by dsimp only [v]; rw [h2] : St.hNode.getD (2 * te) 0 = v).trans (hlv.symm.trans (h1 ▸ hhL_node).symm))
    have hadj_lv : St.activeTree.Adj ⟨lf, hlf_cap, hlf.2.1⟩ ⟨v, hv_cap, hv_b.2⟩ := by
      refine ⟨hlf_ne_v, te, hte_act, ?_⟩
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1 ▸ hhL_node, by dsimp only [v]; rw [h2]⟩
      · right; exact ⟨by dsimp only [v]; rw [h2], h1 ▸ hhL_node⟩
    have hv_deg2 : 2 ≤ St.activeTree.degree ⟨v, hv_cap, hv_b.2⟩ := by
      have hx0_deg : 2 ≤ St.activeTree.degree ⟨x0, hx0_cap, hx0_act⟩ := by
        by_contra hlt0
        have h1 := (hVt.leaf_flag ⟨x0, hx0_cap, hx0_act⟩).1.mpr (by wr_omega)
        dsimp only at h1; wr_omega
      by_contra hlt
      have haux : ∀ {a b : St.ActiveNode} (q : St.activeTree.Walk a b),
          q.IsPath → a = ⟨v, hv_cap, hv_b.2⟩ → b = ⟨x0, hx0_cap, hx0_act⟩ → False := by
        intro a b q hqp ha hb
        cases q with
        | nil => rw [ha] at hb; rw [← hb] at hx0_deg; wr_omega
        | @cons _ w _ hvw q' =>
          subst ha
          have hw_eq : w = ⟨lf, hlf_cap, hlf.2.1⟩ := by
            by_contra hne
            have h2 : 2 ≤ (St.activeTree.neighborFinset ⟨v, hv_cap, hv_b.2⟩).card :=
              Finset.one_lt_card.mpr ⟨w, (SimpleGraph.mem_neighborFinset ..).mpr hvw,
                ⟨lf, hlf_cap, hlf.2.1⟩, (SimpleGraph.mem_neighborFinset ..).mpr hadj_lv.symm, hne⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; wr_omega
          subst hw_eq
          have hnd_q := hqp.support_nodup
          cases q' with
          | nil => exact hne_lx hb
          | @cons _ w2 _ hlw2 _ =>
            have hw2_eq : w2 = ⟨v, hv_cap, hv_b.2⟩ := by
              by_contra hne2
              have h2 : 2 ≤ (St.activeTree.neighborFinset ⟨lf, hlf_cap, hlf.2.1⟩).card :=
                Finset.one_lt_card.mpr ⟨w2, (SimpleGraph.mem_neighborFinset ..).mpr hlw2,
                  ⟨v, hv_cap, hv_b.2⟩, (SimpleGraph.mem_neighborFinset ..).mpr hadj_lv, hne2⟩
              rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; wr_omega
            subst hw2_eq
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd_q
            exact hnd_q.1 (Or.inr (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨q, hqp, _⟩ := hT.existsUnique_path ⟨v, hv_cap, hv_b.2⟩ ⟨x0, hx0_cap, hx0_act⟩
      exact haux q hqp rfl rfl
    have hv_int : St.nIsLeaf.getD v 0 = 0 := by
      have h01 := (hVt.leaf_flag ⟨v, hv_cap, hv_b.2⟩).2
      dsimp only at h01
      have hnot1 : St.nIsLeaf.getD v 0 ≠ 1 := fun h1 => by
        have := (hVt.leaf_flag ⟨v, hv_cap, hv_b.2⟩).1.mp h1; wr_omega
      rcases h01 with h | h <;> wr_omega
    have hheV_e : St.hTorsoE.getD hV 0 ∈ St.hg.toHGraph.edges :=
      (hVt.arena_edge_of_half ⟨v, hv_cap, hv_b.2⟩ hv_deg2 hV hhV_mem).1
    dsimp only; rw [hhL_eq]
    exact ⟨hhL_b.1, hhL_b.2, hhV_b.1, hhV_b.2, hhL_node, hhV_opp, hhV_edge.symm, hte_act,
      hv_b.1, hv_b.2, hv_int, hheV_e, hhV_mem⟩

/-! ## Helper 6a: `sbdRewireOneLeaf` (`O(|inc_S(eU)| + |inc_St(heV)| + 1)`) -/

/-- Rewire one active leaf `lf` of `St`: copy `heV = St.hTorsoE[St.hOpp[St.nEdgeHead[lf]]]` shifted
by `+ vOff` into `S.hg`, update `S.hTorsoE[hU] := heNew` and `S.eToH[heNew] := hU`, delete
`eU = St.nLeafEdge[lf]` from `S.hg`, and link `hU` onto `vNew`. Returns `heNew`. -/
wram_def sbdRewireOneLeaf (copyEdgeP delEdgeP linkHalfP : ℕ)
    (sbdDescP, stDescP, lf, vNew, vOff) {
  hgDstP := mem[sbdDescP + 1]
  nHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hPrevP := mem[sbdDescP + 15]
  hNextP := mem[sbdDescP + 16]
  hTorsoP := mem[sbdDescP + 17]
  eToHP := mem[sbdDescP + 21]
  stHgP := mem[stDescP + 1]
  stLeafEP := mem[stDescP + 4]
  stNHeadP := mem[stDescP + 8]
  stHOppP := mem[stDescP + 13]
  stHTorsoP := mem[stDescP + 17]
  stEIncHP := mem[stHgP + 6]
  stIncVP := mem[stHgP + 8]
  stEiNextP := mem[stHgP + 12]
  eU := mem[stLeafEP + lf]
  hL := mem[stNHeadP + lf]
  hV := mem[stHOppP + hL]
  heV := mem[stHTorsoP + hV]
  hU := mem[eToHP + eU]
  heNew := copyEdgeP(hgDstP, stEIncHP, stIncVP, stEiNextP, heV, vOff)
  mem[hTorsoP + hU] := heNew
  mem[eToHP + heNew] := hU
  x := delEdgeP(hgDstP, eU)
  x := linkHalfP(nHeadP, hNodeP, hPrevP, hNextP, vNew, hU)
  return heNew
}

/-- Input bundle for `sbdRewireOneLeafSpec`. -/
structure RewireOneLeafIn where
  L : SBDLayout
  Lt : SBDLayout
  S : SBDState
  St : SBDState
  G_t : HGraph ℕ ℕ
  lf : ℕ
  vNew : ℕ
  vOff : ℕ
  slotsV : List ℕ

/-- Post-state summary of `sbdRewireOneLeaf`. -/
structure RewireOneLeafPost (I : RewireOneLeafIn) (S' : SBDState) : Prop where
  structV : S'.StructValid
  caps : S'.capN = I.S.capN ∧ S'.capTE = I.S.capTE ∧ S'.capA = I.S.capA ∧
    S'.hg.capV = I.S.hg.capV ∧ S'.hg.capE = I.S.hg.capE ∧ S'.hg.capI = I.S.hg.capI
  hdr : S'.nodeNext = I.S.nodeNext ∧ S'.teNext = I.S.teNext ∧ S'.adhNext = I.S.adhNext ∧
    S'.vNext = I.S.vNext ∧ S'.root = I.S.root
  unchanged : S'.nActive = I.S.nActive ∧ S'.nIsLeaf = I.S.nIsLeaf ∧ S'.nDeg = I.S.nDeg ∧
    S'.nSize = I.S.nSize ∧ S'.nLeafEdge = I.S.nLeafEdge ∧ S'.nParEdge = I.S.nParEdge ∧
    S'.teActive = I.S.teActive ∧ S'.teAdhHead = I.S.teAdhHead ∧ S'.teAdhLen = I.S.teAdhLen ∧
    S'.hOpp = I.S.hOpp ∧ S'.hEdge = I.S.hEdge ∧ S'.aVert = I.S.aVert ∧ S'.aNext = I.S.aNext ∧
    S'.vGlob = I.S.vGlob
  hg_cnt :
    let eU := I.St.nLeafEdge.getD I.lf 0
    let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD I.lf 0) 0
    let heV := I.St.hTorsoE.getD hV 0
    S'.hg.edgeNext = I.S.hg.edgeNext + 1 ∧
    S'.hg.incNext = I.S.hg.incNext + (I.St.hg.toHGraph.inc heV).card ∧
    S'.hg.numEdges = I.S.hg.numEdges ∧
    S'.hg.totalInc + (I.S.hg.toHGraph.inc eU).card =
      I.S.hg.totalInc + (I.St.hg.toHGraph.inc heV).card ∧
    (∀ lv < I.S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ I.S.hg.vDeg.getD lv 0 + 1)
  hg_graph :
    let eU := I.St.nLeafEdge.getD I.lf 0
    let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD I.lf 0) 0
    let heV := I.St.hTorsoE.getD hV 0
    let hU := I.S.eToH.getD eU 0
    S'.hg.toHGraph.edges = (insert I.S.hg.edgeNext I.S.hg.toHGraph.edges).erase eU ∧
    S'.hg.toHGraph.inc I.S.hg.edgeNext = (I.St.hg.toHGraph.inc heV).image (· + I.vOff) ∧
    (∀ e' ≠ I.S.hg.edgeNext, e' ≠ eU → S'.hg.toHGraph.inc e' = I.S.hg.toHGraph.inc e') ∧
    S'.hTorsoE = I.S.hTorsoE.set hU I.S.hg.edgeNext ∧
    S'.eToH = I.S.eToH.set I.S.hg.edgeNext hU
  dll :
    let hU := I.S.eToH.getD (I.St.nLeafEdge.getD I.lf 0) 0
    S'.nEdgeHead.length = I.S.nEdgeHead.length ∧ S'.hPrev.length = I.S.hPrev.length ∧
    S'.hNext.length = I.S.hNext.length ∧
    S'.hNode = I.S.hNode.set hU I.vNew ∧
    ValidDLL (S'.nEdgeHead.getD I.vNew 0) S'.hPrev S'.hNext (2 * I.S.teNext) (hU :: I.slotsV) ∧
    (∀ y ≠ I.vNew, S'.nEdgeHead.getD y 0 = I.S.nEdgeHead.getD y 0) ∧
    (∀ x, x ≠ hU → x ∉ I.slotsV →
      S'.hPrev.getD x 0 = I.S.hPrev.getD x 0 ∧ S'.hNext.getD x 0 = I.S.hNext.getD x 0)
  capVG_eq : S'.capVG = I.S.capVG

def sbdRewireOneLeafSpec (w : ℕ) : Spec RewireOneLeafIn where
  pre := fun I args =>
    let eU := I.St.nLeafEdge.getD I.lf 0
    let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD I.lf 0) 0
    let heV := I.St.hTorsoE.getD hV 0
    let hU := I.S.eToH.getD eU 0
    let kV := (I.St.hg.toHGraph.inc heV).card
    ⌜args = [I.L.descP, I.Lt.descP, I.lf, I.vNew, I.vOff] ∧
      I.S.StructValid ∧ I.St.Valid I.G_t ∧ isLeafNode I.St I.lf ∧
      (∃ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 ∧ I.St.nIsLeaf.getD x 0 = 0) ∧
      eU ∈ I.S.hg.toHGraph.edges ∧
      1 ≤ hU ∧ hU < 2 * I.S.teNext ∧ hU ∉ I.slotsV ∧
      I.vNew < I.S.capN ∧
      ValidDLL (I.S.nEdgeHead.getD I.vNew 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) I.slotsV ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc heV, I.vOff + lv < I.S.hg.capV) ∧
      I.S.hg.edgeNext < I.S.hg.capE ∧
      I.S.hg.incNext + kV ≤ I.S.hg.capI ∧
      I.S.hg.numEdges + 1 < 2 ^ w ∧
      I.S.hg.totalInc + kV < 2 ^ w ∧
      (∀ lv < I.S.hg.capV, I.S.hg.vDeg.getD lv 0 + 1 < 2 ^ w) ∧
      kV + 1 < 2 ^ w ∧
      I.L.AddrsOk I.S w ∧ I.Lt.AddrsOk I.St w⌝ *
    sbdAssn I.L I.S * sbdAssn I.Lt I.St
  post := fun I args r =>
    ⨆ (S' : SBDState),
      ⌜args = [I.L.descP, I.Lt.descP, I.lf, I.vNew, I.vOff] ∧
        r = I.S.hg.edgeNext ∧ RewireOneLeafPost I S' ∧ I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * sbdAssn I.Lt I.St


/-- Rewire every active leaf `lf < St.nodeNext` of `St` in `S`, calling `rewireOneP`. -/
wram_def sbdRewireLeaves (rewireOneP : ℕ) (sbdDescP, stDescP, nodeMapP, vOff) {
  stHdrP := mem[stDescP]
  stNActP := mem[stDescP + 2]
  stNLeafP := mem[stDescP + 3]
  stNHeadP := mem[stDescP + 8]
  stHNodeP := mem[stDescP + 12]
  stHOppP := mem[stDescP + 13]
  stNodeNext := mem[stHdrP]
  lf := 0
  while lf < stNodeNext {
    act := mem[stNActP + lf]
    if act == 1 {
      isL := mem[stNLeafP + lf]
      if isL == 1 {
        hL := mem[stNHeadP + lf]
        hV := mem[stHOppP + hL]
        v := mem[stHNodeP + hV]
        vNew := mem[nodeMapP + v]
        x := rewireOneP(sbdDescP, stDescP, lf, vNew, vOff)
      }
    }
    lf := lf + 1
  }
  return 0
}

/-- Input bundle for `sbdRewireLeavesSpec`. -/
structure RewireLeavesIn where
  L : SBDLayout
  Lt : SBDLayout
  S0 : SBDState
  St : SBDState
  G_t : HGraph ℕ ℕ
  nodeMap : List ℕ
  vOff : ℕ
  initSlots : ℕ → List ℕ

/-- Loop relation after processing leaves `< lf` of `St`. -/
structure RewireLeavesRel (I : RewireLeavesIn) (lf : ℕ) (S : SBDState) : Prop where
  structV : S.StructValid
  caps : S.capN = I.S0.capN ∧ S.capTE = I.S0.capTE ∧ S.capA = I.S0.capA ∧
    S.hg.capV = I.S0.hg.capV ∧ S.hg.capE = I.S0.hg.capE ∧ S.hg.capI = I.S0.hg.capI
  hdr : S.nodeNext = I.S0.nodeNext ∧ S.teNext = I.S0.teNext ∧ S.adhNext = I.S0.adhNext ∧
    S.vNext = I.S0.vNext ∧ S.root = I.S0.root
  unchanged : S.nActive = I.S0.nActive ∧ S.nIsLeaf = I.S0.nIsLeaf ∧ S.nDeg = I.S0.nDeg ∧
    S.nSize = I.S0.nSize ∧ S.nLeafEdge = I.S0.nLeafEdge ∧ S.nParEdge = I.S0.nParEdge ∧
    S.teActive = I.S0.teActive ∧ S.teAdhHead = I.S0.teAdhHead ∧ S.teAdhLen = I.S0.teAdhLen ∧
    S.hOpp = I.S0.hOpp ∧ S.hEdge = I.S0.hEdge ∧ S.aVert = I.S0.aVert ∧ S.aNext = I.S0.aNext ∧
    S.vGlob = I.S0.vGlob
  hg_cnt : S.hg.edgeNext = I.S0.hg.edgeNext + countLeaves I.St lf ∧
    S.hg.incNext = I.S0.hg.incNext + sumLeafDstInc I.St lf ∧
    S.hg.numEdges = I.S0.hg.numEdges ∧
    S.hg.totalInc + sumLeafSrcInc I.S0 I.St lf = I.S0.hg.totalInc + sumLeafDstInc I.St lf ∧
    (∀ lv < I.S0.hg.capV, S.hg.vDeg.getD lv 0 ≤ I.S0.hg.vDeg.getD lv 0 + countLeaves I.St lf)
  old_hg_pres : ∀ e ∈ I.S0.hg.toHGraph.edges,
    (∀ l < lf, isLeafNode I.St l → I.St.nLeafEdge.getD l 0 ≠ e) →
    e ∈ S.hg.toHGraph.edges ∧ S.hg.toHGraph.inc e = I.S0.hg.toHGraph.inc e ∧
    S.eToH.getD e 0 = I.S0.eToH.getD e 0
  new_hg_edges : ∀ e ∈ S.hg.toHGraph.edges,
    (e ∈ I.S0.hg.toHGraph.edges ∧ ∀ l < lf, isLeafNode I.St l → I.St.nLeafEdge.getD l 0 ≠ e) ∨
    (∃ l < lf, isLeafNode I.St l ∧ e = I.S0.hg.edgeNext + countLeaves I.St l)
  rewired_leaf : ∀ l < lf, isLeafNode I.St l →
    let eU := I.St.nLeafEdge.getD l 0
    let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0
    let heV := I.St.hTorsoE.getD hV 0
    let v := I.St.hNode.getD hV 0
    let hU := I.S0.eToH.getD eU 0
    let eNew := I.S0.hg.edgeNext + countLeaves I.St l
    eNew ∈ S.hg.toHGraph.edges ∧
    S.hg.toHGraph.inc eNew = (I.St.hg.toHGraph.inc heV).image (· + I.vOff) ∧
    S.hTorsoE.getD hU 0 = eNew ∧ S.eToH.getD eNew 0 = hU ∧
    S.hNode.getD hU 0 = I.nodeMap.getD v 0
  other_half_pres : ∀ h,
    (∀ l < lf, isLeafNode I.St l → I.S0.eToH.getD (I.St.nLeafEdge.getD l 0) 0 ≠ h) →
    S.hTorsoE.getD h 0 = I.S0.hTorsoE.getD h 0 ∧ S.hNode.getD h 0 = I.S0.hNode.getD h 0
  dll_new : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
    ∃ slots, ValidDLL (S.nEdgeHead.getD (I.nodeMap.getD x 0) 0) S.hPrev S.hNext (2 * S.teNext) slots ∧
      (∀ h, h ∈ slots ↔ h ∈ I.initSlots x ∨
        ∃ l < lf, isLeafNode I.St l ∧
          I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0) 0 = x ∧
          h = I.S0.eToH.getD (I.St.nLeafEdge.getD l 0) 0)
  dll_other : ∀ y < I.S0.capN,
    (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      y ≠ I.nodeMap.getD x 0) →
    S.nEdgeHead.getD y 0 = I.S0.nEdgeHead.getD y 0
  hpn_other : ∀ h,
    (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 → h ∉ I.initSlots x) →
    (∀ l < lf, isLeafNode I.St l → I.S0.eToH.getD (I.St.nLeafEdge.getD l 0) 0 ≠ h) →
    S.hPrev.getD h 0 = I.S0.hPrev.getD h 0 ∧ S.hNext.getD h 0 = I.S0.hNext.getD h 0
  capVG_eq : S.capVG = I.S0.capVG

def sbdRewireLeavesSpec (w : ℕ) : Spec RewireLeavesIn where
  pre := fun I args =>
    ⨆ (nmP : ℕ),
      let nL := countLeaves I.St I.St.nodeNext
      let sDst := sumLeafDstInc I.St I.St.nodeNext
      ⌜args = [I.L.descP, I.Lt.descP, nmP, I.vOff] ∧
        I.S0.StructValid ∧ I.St.Valid I.G_t ∧
        (∃ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 ∧ I.St.nIsLeaf.getD x 0 = 0) ∧
        I.St.nodeNext ≤ I.nodeMap.length ∧
        (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
          I.nodeMap.getD x 0 < I.S0.capN ∧
          ValidDLL (I.S0.nEdgeHead.getD (I.nodeMap.getD x 0) 0) I.S0.hPrev I.S0.hNext
            (2 * I.S0.teNext) (I.initSlots x)) ∧
        (∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
          I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
          I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
          I.nodeMap.getD x₁ 0 = I.nodeMap.getD x₂ 0 → x₁ = x₂) ∧
        (∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
          I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
          I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
          x₁ ≠ x₂ → ∀ h, h ∈ I.initSlots x₁ → h ∉ I.initSlots x₂) ∧
        (∀ l < I.St.nodeNext, isLeafNode I.St l →
          let eU := I.St.nLeafEdge.getD l 0
          let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0
          let heV := I.St.hTorsoE.getD hV 0
          let hU := I.S0.eToH.getD eU 0
          eU ∈ I.S0.hg.toHGraph.edges ∧ 1 ≤ hU ∧ hU < 2 * I.S0.teNext ∧
          (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 → hU ∉ I.initSlots x) ∧
          (∀ lv ∈ I.St.hg.toHGraph.inc heV, I.vOff + lv < I.S0.hg.capV)) ∧
        (∀ l₁ < I.St.nodeNext, ∀ l₂ < I.St.nodeNext,
          isLeafNode I.St l₁ → isLeafNode I.St l₂ → l₁ ≠ l₂ →
          I.St.nLeafEdge.getD l₁ 0 ≠ I.St.nLeafEdge.getD l₂ 0 ∧
          I.S0.eToH.getD (I.St.nLeafEdge.getD l₁ 0) 0 ≠ I.S0.eToH.getD (I.St.nLeafEdge.getD l₂ 0) 0) ∧
        I.S0.hg.edgeNext + nL ≤ I.S0.hg.capE ∧
        I.S0.hg.incNext + sDst ≤ I.S0.hg.capI ∧
        I.S0.hg.numEdges + 1 < 2 ^ w ∧
        I.S0.hg.totalInc + sDst < 2 ^ w ∧
        (∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + nL + 1 < 2 ^ w) ∧
        sDst + 1 < 2 ^ w ∧ 1 < 2 ^ w ∧
        I.L.AddrsOk I.S0 w ∧ I.Lt.AddrsOk I.St w ∧
        nmP + I.nodeMap.length < 2 ^ w⌝ *
      sbdAssn I.L I.S0 * sbdAssn I.Lt I.St * Assn.list nmP I.nodeMap
  post := fun I args r =>
    ⨆ (nmP : ℕ) (S' : SBDState),
      ⌜args = [I.L.descP, I.Lt.descP, nmP, I.vOff] ∧ r = 0 ∧
        RewireLeavesRel I I.St.nodeNext S' ∧ I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * sbdAssn I.Lt I.St * Assn.list nmP I.nodeMap

private lemma rewireLeavesRel_init {I : RewireLeavesIn} (hS0 : I.S0.StructValid)
    (hnmOk : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      I.nodeMap.getD x 0 < I.S0.capN ∧
      ValidDLL (I.S0.nEdgeHead.getD (I.nodeMap.getD x 0) 0) I.S0.hPrev I.S0.hNext
        (2 * I.S0.teNext) (I.initSlots x)) :
    RewireLeavesRel I 0 I.S0 := by
  refine ⟨hS0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, fun _ _ => le_rfl⟩,
    fun _ he _ => ⟨he, rfl, rfl⟩,
    fun _ he => Or.inl ⟨he, fun _ h => (Nat.not_lt_zero _ h).elim⟩,
    fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ => ⟨rfl, rfl⟩,
    fun x hx hA hL => ⟨I.initSlots x, (hnmOk x hx hA hL).2,
      fun h => ⟨Or.inl, fun hr => hr.elim id fun ⟨_, hlt, _⟩ => (Nat.not_lt_zero _ hlt).elim⟩⟩,
    fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩

private lemma rewireLeavesRel_step_skip {I : RewireLeavesIn} {lf : ℕ} {S : SBDState}
    (hRel : RewireLeavesRel I lf S) (hskip : ¬ (I.St.nActive.getD lf 0 = 1 ∧ I.St.nIsLeaf.getD lf 0 = 1)) :
    RewireLeavesRel I (lf + 1) S := by
  have hc : countLeaves I.St (lf + 1) = countLeaves I.St lf := by rw [countLeaves, ite_eq_right hskip, Nat.add_zero]
  have hs1 : sumLeafSrcInc I.S0 I.St (lf + 1) = sumLeafSrcInc I.S0 I.St lf := by
    rw [sumLeafSrcInc, ite_eq_right hskip, Nat.add_zero]
  have hs2 : sumLeafDstInc I.St (lf + 1) = sumLeafDstInc I.St lf := by
    rw [sumLeafDstInc, ite_eq_right hskip, Nat.add_zero]
  have hnotl : ∀ l, isLeafNode I.St l → l ≠ lf := fun l hl heq => hskip (heq ▸ ⟨hl.2.1, hl.2.2⟩)
  refine ⟨hRel.structV, hRel.caps, hRel.hdr, hRel.unchanged,
    ⟨by rw [hc]; exact hRel.hg_cnt.1, by rw [hs2]; exact hRel.hg_cnt.2.1,
     hRel.hg_cnt.2.2.1, by rw [hs1, hs2]; exact hRel.hg_cnt.2.2.2.1,
     fun lv hlv => by rw [hc]; exact hRel.hg_cnt.2.2.2.2 lv hlv⟩,
    fun e he hall => hRel.old_hg_pres e he fun l hl hli => hall l (by wr_omega) hli,
    fun e he => (hRel.new_hg_edges e he).imp
      (fun ⟨h1, h2⟩ => ⟨h1, fun l hl hli => h2 l (by have := hnotl l hli; wr_omega) hli⟩)
      (fun ⟨l, hl, hli, heq⟩ => ⟨l, by wr_omega, hli, heq⟩),
    fun l hl hli => hRel.rewired_leaf l (by have := hnotl l hli; wr_omega) hli,
    fun h hall => hRel.other_half_pres h fun l hl hli => hall l (by wr_omega) hli,
    fun x hx hA hL => by
      obtain ⟨slots, hdll, hiff⟩ := hRel.dll_new x hx hA hL
      refine ⟨slots, hdll, fun h => (hiff h).trans ⟨fun hr => hr.imp id fun ⟨l, hl, hli, hr2⟩ => ⟨l, by wr_omega, hli, hr2⟩,
        fun hr => hr.imp id fun ⟨l, hl, hli, hr2⟩ => ⟨l, by have := hnotl l hli; wr_omega, hli, hr2⟩⟩⟩,
    hRel.dll_other,
    fun h h1 h2 => hRel.hpn_other h h1 fun l hl hli => h2 l (by wr_omega) hli,
    hRel.capVG_eq⟩

private lemma rewireLeavesRel_step_leaf {I : RewireLeavesIn} {lf : ℕ} {S S' : SBDState}
    {slotsV : List ℕ}
    (hVt : I.St.Valid I.G_t)
    (hintEx : ∃ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 ∧ I.St.nIsLeaf.getD x 0 = 0)
    (hlf : isLeafNode I.St lf)
    (hnmInj : ∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
      I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
      I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
      I.nodeMap.getD x₁ 0 = I.nodeMap.getD x₂ 0 → x₁ = x₂)
    (hinitDisj : ∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
      I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
      I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
      x₁ ≠ x₂ → ∀ h, h ∈ I.initSlots x₁ → h ∉ I.initSlots x₂)
    (hlfOk : ∀ l < I.St.nodeNext, isLeafNode I.St l →
      let eU := I.St.nLeafEdge.getD l 0
      let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0
      let heV := I.St.hTorsoE.getD hV 0
      let hU := I.S0.eToH.getD eU 0
      eU ∈ I.S0.hg.toHGraph.edges ∧ 1 ≤ hU ∧ hU < 2 * I.S0.teNext ∧
      (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 → hU ∉ I.initSlots x) ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc heV, I.vOff + lv < I.S0.hg.capV))
    (hlfInj : ∀ l₁ < I.St.nodeNext, ∀ l₂ < I.St.nodeNext,
      isLeafNode I.St l₁ → isLeafNode I.St l₂ → l₁ ≠ l₂ →
      I.St.nLeafEdge.getD l₁ 0 ≠ I.St.nLeafEdge.getD l₂ 0 ∧
      I.S0.eToH.getD (I.St.nLeafEdge.getD l₁ 0) 0 ≠ I.S0.eToH.getD (I.St.nLeafEdge.getD l₂ 0) 0)
    (hRel : RewireLeavesRel I lf S)
    (hV_iff : ∀ h, h ∈ slotsV ↔ h ∈ I.initSlots (I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD lf 0) 0) 0) ∨
      ∃ l < lf, isLeafNode I.St l ∧
        I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0) 0 =
          I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD lf 0) 0) 0 ∧
        h = I.S0.eToH.getD (I.St.nLeafEdge.getD l 0) 0)
    (hPost : RewireOneLeafPost
      ⟨I.L, I.Lt, S, I.St, I.G_t, lf,
       I.nodeMap.getD (I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD lf 0) 0) 0) 0,
       I.vOff, slotsV⟩ S') :
    RewireLeavesRel I (lf + 1) S' := by
  have hlopp := leaf_opp_internal hVt hintEx hlf
  wr_set eU := I.St.nLeafEdge.getD lf 0
  wr_set hL := I.St.nEdgeHead.getD lf 0
  wr_set hV := I.St.hOpp.getD hL 0
  wr_set heV := I.St.hTorsoE.getD hV 0
  wr_set v := I.St.hNode.getD hV 0
  have heU_pres := hRel.old_hg_pres eU (hlfOk lf hlf.1 hlf).1 (fun l hl hli =>
    (hlfInj l (by have := hlf.1; wr_omega) lf hlf.1 hli hlf (by wr_omega)).1)
  have hhU_eq : S.eToH.getD eU 0 = I.S0.eToH.getD eU 0 := heU_pres.2.2
  have hinc_eU : S.hg.toHGraph.inc eU = I.S0.hg.toHGraph.inc eU := heU_pres.2.1
  wr_set hU := I.S0.eToH.getD eU 0
  have hc : countLeaves I.St (lf + 1) = countLeaves I.St lf + 1 := by
    rw [countLeaves, ite_eq_left ⟨hlf.2.1, hlf.2.2⟩]
  have hs1 : sumLeafSrcInc I.S0 I.St (lf + 1) = sumLeafSrcInc I.S0 I.St lf + (I.S0.hg.toHGraph.inc eU).card := by
    rw [sumLeafSrcInc, ite_eq_left ⟨hlf.2.1, hlf.2.2⟩]
  have hs2 : sumLeafDstInc I.St (lf + 1) = sumLeafDstInc I.St lf + (I.St.hg.toHGraph.inc heV).card := by
    rw [sumLeafDstInc, ite_eq_left ⟨hlf.2.1, hlf.2.2⟩]
  have heN : S.hg.edgeNext = I.S0.hg.edgeNext + countLeaves I.St lf := hRel.hg_cnt.1
  have hPost_hT : S'.hTorsoE = S.hTorsoE.set hU S.hg.edgeNext := by
    have := hPost.hg_graph.2.2.2.1; dsimp only at this; rw [hhU_eq] at this; exact this
  have hPost_e2H : S'.eToH = S.eToH.set S.hg.edgeNext hU := by
    have := hPost.hg_graph.2.2.2.2; dsimp only at this; rw [hhU_eq] at this; exact this
  have hPost_hN : S'.hNode = S.hNode.set hU (I.nodeMap.getD v 0) := by
    have := hPost.dll.2.2.2.1; dsimp only at this; rw [hhU_eq] at this; exact this
  have hPost_edges : S'.hg.toHGraph.edges = (insert S.hg.edgeNext S.hg.toHGraph.edges).erase eU :=
    hPost.hg_graph.1
  have hPost_incN : S'.hg.toHGraph.inc S.hg.edgeNext = (I.St.hg.toHGraph.inc heV).image (· + I.vOff) :=
    hPost.hg_graph.2.1
  have hPost_incO : ∀ e' ≠ S.hg.edgeNext, e' ≠ eU → S'.hg.toHGraph.inc e' = S.hg.toHGraph.inc e' :=
    hPost.hg_graph.2.2.1
  have hPost_dllO : ∀ x, x ≠ hU → x ∉ slotsV → S'.hPrev.getD x 0 = S.hPrev.getD x 0 ∧ S'.hNext.getD x 0 = S.hNext.getD x 0 := by
    have := hPost.dll.2.2.2.2.2.2; dsimp only at this; rw [hhU_eq] at this; exact this
  have hPost_nEHO : ∀ y ≠ I.nodeMap.getD v 0, S'.nEdgeHead.getD y 0 = S.nEdgeHead.getD y 0 :=
    hPost.dll.2.2.2.2.2.1
  have hPost_cnt : S'.hg.edgeNext = S.hg.edgeNext + 1 ∧
      S'.hg.incNext = S.hg.incNext + (I.St.hg.toHGraph.inc heV).card ∧
      S'.hg.numEdges = S.hg.numEdges ∧
      S'.hg.totalInc + (I.S0.hg.toHGraph.inc eU).card =
        S.hg.totalInc + (I.St.hg.toHGraph.inc heV).card ∧
      (∀ lv < I.S0.hg.capV, S'.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + 1) := by
    have h1 := hPost.hg_cnt; dsimp only at h1; rw [hinc_eU] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun lv hlv => h1.2.2.2.2 lv (hRel.caps.2.2.2.1.symm ▸ hlv)⟩
  have heU_lt_eN : eU < S.hg.edgeNext := (hRel.structV.hg_valid.mem_edges_iff.mp heU_pres.1).1
  have hhU_lt_hT : hU < S.hTorsoE.length := by
    rw [hRel.structV.len_hTorsoE, hRel.caps.2.1]
    have := (hlfOk lf hlf.1 hlf).2.2.1
    have htl := hRel.structV.teNext_le; rw [hRel.hdr.2.1, hRel.caps.2.1] at htl
    dsimp only [hU, eU]; wr_omega
  have hhU_lt_hN : hU < S.hNode.length := by
    rw [hRel.structV.len_hNode, hRel.caps.2.1]
    have := (hlfOk lf hlf.1 hlf).2.2.1; have htl := hRel.structV.teNext_le
    rw [hRel.hdr.2.1, hRel.caps.2.1] at htl; dsimp only [hU, eU]; wr_omega
  have heN_lt_e2H : S.hg.edgeNext < S.eToH.length := by
    rw [hRel.structV.len_eToH]; have := hPost.structV.hg_valid.edgeNext_le
    rw [hPost_cnt.1, hPost.caps.2.2.2.2.1] at this; exact Nat.lt_of_succ_le this
  refine ⟨hPost.structV,
    ⟨hPost.caps.1.trans hRel.caps.1, hPost.caps.2.1.trans hRel.caps.2.1,
     hPost.caps.2.2.1.trans hRel.caps.2.2.1, hPost.caps.2.2.2.1.trans hRel.caps.2.2.2.1,
     hPost.caps.2.2.2.2.1.trans hRel.caps.2.2.2.2.1, hPost.caps.2.2.2.2.2.trans hRel.caps.2.2.2.2.2⟩,
    ⟨hPost.hdr.1.trans hRel.hdr.1, hPost.hdr.2.1.trans hRel.hdr.2.1,
     hPost.hdr.2.2.1.trans hRel.hdr.2.2.1, hPost.hdr.2.2.2.1.trans hRel.hdr.2.2.2.1,
     hPost.hdr.2.2.2.2.trans hRel.hdr.2.2.2.2⟩,
    ⟨hPost.unchanged.1.trans hRel.unchanged.1, hPost.unchanged.2.1.trans hRel.unchanged.2.1,
     hPost.unchanged.2.2.1.trans hRel.unchanged.2.2.1, hPost.unchanged.2.2.2.1.trans hRel.unchanged.2.2.2.1,
     hPost.unchanged.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hRel.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hPost.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hRel.unchanged.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨by rw [hPost_cnt.1, heN, hc]; wr_omega,
     by rw [hPost_cnt.2.1, hRel.hg_cnt.2.1, hs2]; wr_omega,
     by rw [hPost_cnt.2.2.1, hRel.hg_cnt.2.2.1],
     by have h1 := hPost_cnt.2.2.2.1; have h2 := hRel.hg_cnt.2.2.2.1; rw [hs1, hs2]; wr_omega,
     fun lv hlv => by have h1 := hPost_cnt.2.2.2.2 lv hlv; have h2 := hRel.hg_cnt.2.2.2.2 lv hlv; rw [hc]; wr_omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `old_hg_pres`
    intro e he hall
    have hne_eU : e ≠ eU := (hall lf (by wr_omega) hlf).symm
    have ho := hRel.old_hg_pres e he fun l hl hli => hall l (by wr_omega) hli
    have hne_eN : e ≠ S.hg.edgeNext := by
      have := (hRel.structV.hg_valid.mem_edges_iff.mp ho.1).1; wr_omega
    refine ⟨by rw [hPost_edges, Finset.mem_erase, Finset.mem_insert]; exact ⟨hne_eU, Or.inr ho.1⟩,
      (hPost_incO e hne_eN hne_eU).trans ho.2.1,
      by rw [hPost_e2H, hg_getD_set_ne (Ne.symm hne_eN)]; exact ho.2.2⟩
  · -- `new_hg_edges`
    intro e he
    rw [hPost_edges, Finset.mem_erase, Finset.mem_insert] at he
    rcases he with ⟨hne_eU, rfl | heS⟩
    · exact Or.inr ⟨lf, by wr_omega, hlf, heN⟩
    · rcases hRel.new_hg_edges e heS with ⟨h1, h2⟩ | ⟨l, hl, hli, heq⟩
      · left; refine ⟨h1, fun l hl hli => ?_⟩
        by_cases hll : l = lf
        · subst hll; exact Ne.symm hne_eU
        · exact h2 l (by wr_omega) hli
      · exact Or.inr ⟨l, by wr_omega, hli, heq⟩
  · -- `rewired_leaf`
    intro l hl hli
    by_cases hll : l = lf
    · subst hll
      dsimp only
      rw [← heN]
      refine ⟨by rw [hPost_edges, Finset.mem_erase, Finset.mem_insert]; exact ⟨by wr_omega, Or.inl rfl⟩,
        hPost_incN,
        by rw [hPost_hT, hg_getD_set_self hhU_lt_hT],
        by rw [hPost_e2H, hg_getD_set_self heN_lt_e2H],
        by rw [hPost_hN, hg_getD_set_self hhU_lt_hN]⟩
    · have hl' : l < lf := by wr_omega
      have hp := hRel.rewired_leaf l hl' hli
      have hcnt_lt : countLeaves I.St l < countLeaves I.St lf := countLeaves_lt I.St hl' ⟨hli.2.1, hli.2.2⟩
      wr_set eNew' := I.S0.hg.edgeNext + countLeaves I.St l
      have hne_eN : eNew' ≠ S.hg.edgeNext := by wr_omega
      have hne_eU : eNew' ≠ eU := by
        have hmem := (hlfOk lf hlf.1 hlf).1
        simp only [HGState.toHGraph, Finset.mem_filter, Finset.mem_range] at hmem
        wr_omega
      have hne_hU : I.S0.eToH.getD (I.St.nLeafEdge.getD l 0) 0 ≠ hU :=
        (hlfInj l (by have := hlf.1; wr_omega) lf hlf.1 hli hlf hll).2
      refine ⟨by rw [hPost_edges, Finset.mem_erase, Finset.mem_insert]; exact ⟨hne_eU, Or.inr hp.1⟩,
        (hPost_incO eNew' hne_eN hne_eU).trans hp.2.1,
        by rw [hPost_hT, hg_getD_set_ne (Ne.symm hne_hU)]; exact hp.2.2.1,
        by rw [hPost_e2H, hg_getD_set_ne (Ne.symm hne_eN)]; exact hp.2.2.2.1,
        by rw [hPost_hN, hg_getD_set_ne (Ne.symm hne_hU)]; exact hp.2.2.2.2⟩
  · -- `other_half_pres`
    intro h hall
    have hne : h ≠ hU := (hall lf (by wr_omega) hlf).symm
    have ho := hRel.other_half_pres h fun l hl hli => hall l (by wr_omega) hli
    exact ⟨by rw [hPost_hT, hg_getD_set_ne (Ne.symm hne)]; exact ho.1,
           by rw [hPost_hN, hg_getD_set_ne (Ne.symm hne)]; exact ho.2⟩
  · -- `dll_new`
    intro x hx hA hL_x
    by_cases hxv : x = v
    · subst hxv
      have hdllV' : ValidDLL (S'.nEdgeHead.getD (I.nodeMap.getD v 0) 0) S'.hPrev S'.hNext
          (2 * S'.teNext) (hU :: slotsV) := by
        rw [hPost.hdr.2.1]; have := hPost.dll.2.2.2.2.1; dsimp only at this; rw [hhU_eq] at this; exact this
      refine ⟨hU :: slotsV, hdllV', fun h => ?_⟩
      simp only [List.mem_cons, hV_iff]
      constructor
      · rintro (rfl | h1 | ⟨l, hl, hli, hvx, rfl⟩)
        · exact Or.inr ⟨lf, by wr_omega, hlf, rfl, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨l, by wr_omega, hli, hvx, rfl⟩
      · rintro (h1 | ⟨l, hl, hli, hvx, rfl⟩)
        · exact Or.inr (Or.inl h1)
        · by_cases hll : l = lf
          · subst hll; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨l, by wr_omega, hli, hvx, rfl⟩)
    · obtain ⟨slots, hdll, hiff⟩ := hRel.dll_new x hx hA hL_x
      have hne_nm : I.nodeMap.getD x 0 ≠ I.nodeMap.getD v 0 := fun hEq =>
        hxv (hnmInj x hx v hlopp.2.2.2.2.2.2.2.2.1 hA hL_x
          hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 hEq)
      have hdll' : ValidDLL (S'.nEdgeHead.getD (I.nodeMap.getD x 0) 0) S'.hPrev S'.hNext
          (2 * S'.teNext) slots := by
        rw [hPost.hdr.2.1, hPost_nEHO _ hne_nm]
        refine validDLL_of_eq_rew hdll fun s hs => hPost_dllO s ?_ ?_
        · rcases (hiff s).mp hs with hs1 | ⟨l, hl, hli, _, rfl⟩
          · intro hEq; exact (hlfOk lf hlf.1 hlf).2.2.2.1 x hx hA hL_x (by change hU ∈ I.initSlots x; rw [← hEq]; exact hs1)
          · exact (hlfInj l (by have := hlf.1; wr_omega) lf hlf.1 hli hlf (by wr_omega)).2
        · intro hsV
          rcases (hiff s).mp hs with hs1 | ⟨l, hl, hli, hvx, rfl⟩
          · rcases (hV_iff s).mp hsV with hs2 | ⟨l, hl, hli, _, rfl⟩
            · exact hinitDisj x hx v hlopp.2.2.2.2.2.2.2.2.1 hA hL_x
                hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 hxv s hs1 hs2
            · exact (hlfOk l (by have := hlf.1; wr_omega) hli).2.2.2.1 x hx hA hL_x hs1
          · rcases (hV_iff _).mp hsV with hs2 | ⟨l2, hl2, hli2, hvx2, hEq⟩
            · exact (hlfOk l (by have := hlf.1; wr_omega) hli).2.2.2.1 v hlopp.2.2.2.2.2.2.2.2.1
                hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 hs2
            · by_cases hll : l = l2
              · subst hll; exact hxv (hvx.symm.trans hvx2)
              · exact (hlfInj l (by have := hlf.1; wr_omega) l2 (by have := hlf.1; wr_omega) hli hli2 hll).2 hEq
      refine ⟨slots, hdll', fun h => (hiff h).trans ⟨fun hr => hr.imp id fun ⟨l, hl, hli, hr2⟩ => ⟨l, by wr_omega, hli, hr2⟩,
        fun hr => hr.imp id fun ⟨l, hl, hli, hvx, hEq⟩ => ⟨l, ?_, hli, hvx, hEq⟩⟩⟩
      by_cases hll : l = lf
      · subst hll; exact (hxv hvx.symm).elim
      · wr_omega
  · -- `dll_other`
    intro y hy hall
    have hne : y ≠ I.nodeMap.getD v 0 :=
      hall v hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
    exact (hPost_nEHO y hne).trans (hRel.dll_other y hy hall)
  · -- `hpn_other`
    intro h h1 h2
    have hne : h ≠ hU := (h2 lf (by wr_omega) hlf).symm
    have hnotV : h ∉ slotsV := fun hm => by
      rcases (hV_iff h).mp hm with hm1 | ⟨l, hl, hli, _, rfl⟩
      · exact h1 v hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 hm1
      · exact h2 l (by wr_omega) hli rfl
    have hp := hPost_dllO h hne hnotV
    have ho := hRel.hpn_other h h1 fun l hl hli => h2 l (by wr_omega) hli
    exact ⟨hp.1.trans ho.1, hp.2.trans ho.2⟩
  · exact hPost.capVG_eq.trans hRel.capVG_eq

set_option maxHeartbeats 600000 in
theorem sbdRewireLeaves_meets {w : ℕ} {p : Program} {f rewireOneP : ℕ}
    (hp : p.procs[f]? = some (sbdRewireLeaves rewireOneP))
    (hOne : Meets w p rewireOneP ((sbdRewireOneLeafSpec w).withCost fun I _ =>
      let eU := I.St.nLeafEdge.getD I.lf 0
      let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD I.lf 0) 0
      let heV := I.St.hTorsoE.getD hV 0
      250 * ((I.S.hg.toHGraph.inc eU).card + (I.St.hg.toHGraph.inc heV).card) + 450)) :
    Meets w p f ((sbdRewireLeavesSpec w).withCost fun I _ =>
      250 * sumLeafInc I.S0 I.St I.St.nodeNext + 550 * I.St.nodeNext + 100) := by
  sep_enter I with hS0 hVt hintEx hnmL hnmOk hnmInj hinitDisj hlfOk hlfInj
    heCap hiCap hnumW htotW hvDegW hkW h1W hAdS0 hAdSt hnmP
  have hD23_St := hAdSt.descP; have hH5_St := hAdSt.hdrP
  sep_apply (sbdAssn_unfold I.Lt I.St)
  sep_apply (sbd_list_23_eq I.Lt)
  sep_step; try subst hstHdrP
  sep_step; try subst hstNActP
  sep_step; try subst hstNLeafP
  sep_step; try subst hstNHeadP
  sep_step; try subst hstHNodeP
  sep_step; try subst hstHOppP
  sep_apply (sbd_list_23_eq I.Lt).symm
  sep_apply (sbd_list_5_rew I.Lt.hdrP I.St.nodeNext I.St.teNext I.St.adhNext I.St.vNext I.St.root)
  sep_step; try subst hstNodeNext
  sep_apply (sbd_list_5_rew I.Lt.hdrP I.St.nodeNext I.St.teNext I.St.adhNext I.St.vNext I.St.root).symm
  sep_apply (sbdAssn_unfold I.Lt I.St).symm
  sep_step -- lf := 0
  -- Registers: [sbdDescP, stDescP, nodeMapP, vOff, stHdrP, stNActP, stNLeafP, stNHeadP,
  --             stHNodeP, stHOppP, stNodeNext, lf, act, isL, hL, hV, v, vNew, x]
  sep_while (fun (q : ℕ × SBDState × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, I.Lt.descP, nmP, I.vOff, I.Lt.hdrP, I.Lt.nActiveP, I.Lt.nIsLeafP,
       I.Lt.nEdgeHeadP, I.Lt.hNodeP, I.Lt.hOppP, I.St.nodeNext,
       q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2],
      q.1 ≤ I.St.nodeNext ∧ RewireLeavesRel I q.1 q.2.1 ∧ I.L.AddrsOk q.2.1 w,
      250 * (sumLeafInc I.S0 I.St I.St.nodeNext - sumLeafInc I.S0 I.St q.1) +
        550 * (I.St.nodeNext - q.1) + 25,
      [sbdAssn I.L q.2.1, sbdAssn I.Lt I.St, Assn.list nmP I.nodeMap]⟩ : SInv))
    (fun q => I.St.nodeNext - q.1)
    from (0, I.S0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨qlf, qS, qact, qisL, qhL, qhV, qv, qvN, qx⟩
  · have hRel := hinv_1
    have hAdQ := hinv_2
    have hlf_lt : qlf < I.St.nodeNext := hcond
    have hlf_cap : qlf < I.St.capN := lt_of_lt_of_le hlf_lt hVt.nodeNext_le
    have hlf_act : qlf < I.St.nActive.length := by rw [hVt.len_nActive]; exact hlf_cap
    have hlf_isl : qlf < I.St.nIsLeaf.length := by rw [hVt.len_nIsLeaf]; exact hlf_cap
    have hlf_nh : qlf < I.St.nEdgeHead.length := by rw [hVt.len_nEdgeHead]; exact hlf_cap
    have hA_stAct : I.Lt.nActiveP + I.St.nActive.length < 2 ^ w := by rw [hVt.len_nActive]; exact hAdSt.nActiveP
    have hA_stIsL : I.Lt.nIsLeafP + I.St.nIsLeaf.length < 2 ^ w := by rw [hVt.len_nIsLeaf]; exact hAdSt.nIsLeafP
    have hA_stNH : I.Lt.nEdgeHeadP + I.St.nEdgeHead.length < 2 ^ w := by rw [hVt.len_nEdgeHead]; exact hAdSt.nEdgeHeadP
    have hA_stHO : I.Lt.hOppP + I.St.hOpp.length < 2 ^ w := by rw [hVt.len_hOpp]; exact hAdSt.hOppP
    have hA_stHN : I.Lt.hNodeP + I.St.hNode.length < 2 ^ w := by rw [hVt.len_hNode]; exact hAdSt.hNodeP
    have hact_g : I.St.nActive[qlf]'hlf_act = I.St.nActive.getD qlf 0 := (List.getD_eq_getElem I.St.nActive 0 hlf_act).symm
    have hisL_g : I.St.nIsLeaf[qlf]'hlf_isl = I.St.nIsLeaf.getD qlf 0 := (List.getD_eq_getElem I.St.nIsLeaf 0 hlf_isl).symm
    have hnh_g : I.St.nEdgeHead[qlf]'hlf_nh = I.St.nEdgeHead.getD qlf 0 := (List.getD_eq_getElem I.St.nEdgeHead 0 hlf_nh).symm
    have hsum_le := sumLeafInc_mono I.S0 I.St (show qlf + 1 ≤ I.St.nodeNext by wr_omega)
    sep_apply (sbdAssn_unfold I.Lt I.St)
    sep_apply (sbdNodeAssn_unfold I.Lt I.St)
    sep_step; rw [hact_g] at *; try subst act
    sep_step -- if act == 1
    · have hact1 : I.St.nActive.getD qlf 0 = 1 := by assumption
      sep_step -- seq assoc
      sep_step; rw [hisL_g] at *; try subst isL
      sep_step -- if isL == 1
      · have hisL1 : I.St.nIsLeaf.getD qlf 0 = 1 := by assumption
        have hlf_node : isLeafNode I.St qlf := ⟨hlf_lt, hact1, hisL1⟩
        have hlopp := leaf_opp_internal hVt hintEx hlf_node
        wr_set hL := I.St.nEdgeHead.getD qlf 0
        wr_set hV := I.St.hOpp.getD hL 0
        wr_set v := I.St.hNode.getD hV 0
        wr_set eU := I.St.nLeafEdge.getD qlf 0
        wr_set heV := I.St.hTorsoE.getD hV 0
        have hhL_ho : hL < I.St.hOpp.length := by rw [hVt.len_hOpp]; have := hVt.teNext_le; wr_omega
        have hhV_hn : hV < I.St.hNode.length := by rw [hVt.len_hNode]; have := hVt.teNext_le; wr_omega
        have hv_nm : v < I.nodeMap.length := by have h1 := hlopp.2.2.2.2.2.2.2.2.1; dsimp only [v] at h1 ⊢; exact lt_of_lt_of_le h1 hnmL
        have hho_g : I.St.hOpp[hL]'hhL_ho = hV := (List.getD_eq_getElem I.St.hOpp 0 hhL_ho).symm
        have hhn_g : I.St.hNode[hV]'hhV_hn = v := (List.getD_eq_getElem I.St.hNode 0 hhV_hn).symm
        have hnm_g : I.nodeMap[v]'hv_nm = I.nodeMap.getD v 0 := (List.getD_eq_getElem I.nodeMap 0 hv_nm).symm
        sep_apply (sbdEdgeAssn_unfold I.Lt I.St)
        sep_step; sep_step; rw [hnh_g] at *; try subst hL_1
        sep_step; sep_step; rw [hho_g] at *; try subst hV_1
        sep_step; sep_step; rw [hhn_g] at *; try subst v_1
        sep_step; sep_step; rw [hnm_g] at *; try subst vNew
        sep_apply (sbdEdgeAssn_unfold I.Lt I.St).symm
        sep_apply (sbdNodeAssn_unfold I.Lt I.St).symm
        sep_apply (sbdAssn_unfold I.Lt I.St).symm
        obtain ⟨slotsV, hdllV, hV_iff⟩ := hRel.dll_new v hlopp.2.2.2.2.2.2.2.2.1
          hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1
        have heU_pres := hRel.old_hg_pres eU (hlfOk qlf hlf_lt hlf_node).1 fun l hl hli =>
          (hlfInj l (by wr_omega) qlf hlf_lt hli hlf_node (by wr_omega)).1
        have hSV_q := hRel.structV
        have heU_e1 : eU ∈ qS.hg.toHGraph.edges := heU_pres.1
        have hhU_eq : qS.eToH.getD eU 0 = I.S0.eToH.getD eU 0 := heU_pres.2.2
        have hinc_eU : qS.hg.toHGraph.inc eU = I.S0.hg.toHGraph.inc eU := heU_pres.2.1
        have hhU_pos1 : 1 ≤ qS.eToH.getD eU 0 := by rw [hhU_eq]; exact (hlfOk qlf hlf_lt hlf_node).2.1
        have hhU_lt1 : qS.eToH.getD eU 0 < 2 * qS.teNext := by
          rw [hhU_eq, hRel.hdr.2.1]; exact (hlfOk qlf hlf_lt hlf_node).2.2.1
        have hhU_notV : qS.eToH.getD eU 0 ∉ slotsV := by
          rw [hhU_eq]; intro hm
          rcases (hV_iff _).mp hm with hm1 | ⟨l, hl, hli, _, hEq⟩
          · exact (hlfOk qlf hlf_lt hlf_node).2.2.2.1 v hlopp.2.2.2.2.2.2.2.2.1
              hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1 hm1
          · exact (hlfInj l (by wr_omega) qlf hlf_lt hli hlf_node (by wr_omega)).2 hEq.symm
        have hvN_lt1 : I.nodeMap.getD v 0 < qS.capN := by
          rw [hRel.caps.1]
          exact (hnmOk v hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1).1
        have hincV1 : ∀ lv ∈ I.St.hg.toHGraph.inc heV, I.vOff + lv < qS.hg.capV := fun lv hlv => by
          rw [hRel.caps.2.2.2.1]; exact (hlfOk qlf hlf_lt hlf_node).2.2.2.2 lv hlv
        have hcnt_step : countLeaves I.St (qlf + 1) = countLeaves I.St qlf + 1 := by
          rw [countLeaves, ite_eq_left ⟨hact1, hisL1⟩]
        have hcnt_le := countLeaves_mono I.St (show qlf + 1 ≤ I.St.nodeNext by wr_omega)
        have hd_step : sumLeafDstInc I.St (qlf + 1) = sumLeafDstInc I.St qlf + (I.St.hg.toHGraph.inc heV).card := by
          rw [sumLeafDstInc, ite_eq_left ⟨hact1, hisL1⟩]
        have hd_le := sumLeafDstInc_mono I.St (show qlf + 1 ≤ I.St.nodeNext by wr_omega)
        have hsum_step : sumLeafInc I.S0 I.St (qlf + 1) = sumLeafInc I.S0 I.St qlf +
            ((I.S0.hg.toHGraph.inc eU).card + (I.St.hg.toHGraph.inc heV).card) := by
          rw [sumLeafInc, ite_eq_left ⟨hact1, hisL1⟩]
        have heCap1 : qS.hg.edgeNext < qS.hg.capE := by rw [hRel.hg_cnt.1, hRel.caps.2.2.2.2.1]; wr_omega
        have hiCap1 : qS.hg.incNext + (I.St.hg.toHGraph.inc heV).card ≤ qS.hg.capI := by
          rw [hRel.hg_cnt.2.1, hRel.caps.2.2.2.2.2]; wr_omega
        have hnumW1 : qS.hg.numEdges + 1 < 2 ^ w := by rw [hRel.hg_cnt.2.2.1]; exact hnumW
        have htotW1 : qS.hg.totalInc + (I.St.hg.toHGraph.inc heV).card < 2 ^ w := by
          have := hRel.hg_cnt.2.2.2.1; wr_omega
        have hvDegW1 : ∀ lv < qS.hg.capV, qS.hg.vDeg.getD lv 0 + 1 < 2 ^ w := fun lv hlv => by
          have h1 := hRel.hg_cnt.2.2.2.2 lv (hRel.caps.2.2.2.1 ▸ hlv)
          have h2 := hvDegW lv (hRel.caps.2.2.2.1 ▸ hlv); wr_omega
        have hkW1 : (I.St.hg.toHGraph.inc heV).card + 1 < 2 ^ w := by wr_omega
        sep_step from (⟨I.L, I.Lt, qS, I.St, I.G_t, qlf, I.nodeMap.getD v 0, I.vOff, slotsV⟩ : RewireOneLeafIn)
        clear hSV_q heU_e1 hhU_pos1 hhU_lt1 hhU_notV hvN_lt1 hdllV hincV1 heCap1 hiCap1 hnumW1 htotW1 hvDegW1 hkW1
        have hRel' := rewireLeavesRel_step_leaf hVt hintEx hlf_node hnmInj hinitDisj hlfOk hlfInj hRel hV_iff ‹_›
        sep_step -- lf := lf + 1
        · dsimp only [heV, hV, hL, eU] at hinc_eU hsum_step ⊢; rw [hinc_eU, hsum_step]; wr_omega
      · -- `isL ≠ 1`
        sep_apply (sbdNodeAssn_unfold I.Lt I.St).symm
        sep_apply (sbdAssn_unfold I.Lt I.St).symm
        have hskip : ¬ (I.St.nActive.getD qlf 0 = 1 ∧ I.St.nIsLeaf.getD qlf 0 = 1) := fun h => by wr_omega
        have hsum_step : sumLeafInc I.S0 I.St (qlf + 1) = sumLeafInc I.S0 I.St qlf := by
          rw [sumLeafInc, ite_eq_right hskip, Nat.add_zero]
        have hRel' := rewireLeavesRel_step_skip hRel hskip
        sep_step; sep_step
    · -- `act ≠ 1`
      sep_apply (sbdNodeAssn_unfold I.Lt I.St).symm
      sep_apply (sbdAssn_unfold I.Lt I.St).symm
      have hskip : ¬ (I.St.nActive.getD qlf 0 = 1 ∧ I.St.nIsLeaf.getD qlf 0 = 1) := fun h => by wr_omega
      have hsum_step : sumLeafInc I.S0 I.St (qlf + 1) = sumLeafInc I.S0 I.St qlf := by
        rw [sumLeafInc, ite_eq_right hskip, Nat.add_zero]
      have hRel' := rewireLeavesRel_step_skip hRel hskip
      sep_step; sep_step
  · have hEq : qlf = I.St.nodeNext := by wr_omega
    subst hEq
    sep_run
  · exact rewireLeavesRel_init hS0 hnmOk

end MinorDecomp
