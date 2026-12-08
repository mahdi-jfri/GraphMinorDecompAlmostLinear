module

public import MinorDecomp.Lean.SBDRefine
public import MinorDecomp.Lean.TangleUnbrAlgoRefineMath
public import MinorDecomp.Lean.TangleUnbrAlgoSharedMark
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.5 refinement pass using `sbdRefineBySet` and Lemma 8.5

This file proves the specification `tangleUnbrRefine_meets` for the `sbdRefineBySet` loop
(`MinorDecomp/Lean/SBDRefine.lean`), calling `sbdReplaceNode_meets`
(`MinorDecomp/Lean/SBDReplace.lean`) directly and
transferring the Main Lemma 4.5 invariants (`AllIntSepMixedKWL`, `AtMostOneNonWLNbr`, and
`IsTangleUnbreakable`) across every node replacement via `isReplacedState_transfer_main45`.

The stores of the refinements share one `gMark` array of `capVG` zero words at `gmP`, as Phase 1
builds them. So the loop holds the stores without `gMark` (`sbdListAssnNoG`) and the shared array,
and lends the array to the store of the node it replaces. The post also bounds the growth of every
counter of the store, and keeps every capacity (`RefineGrowth`).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## A cost bound for `replaceNodeWork` -/

/-- **A bound on the replacement work.** For any valid refinement store `St` of
`S.torsoHGraph t` with `St.nodeNext ≤ 2 * m + 1` and `St.teNext ≤ 2 * m + 1`, the 5-phase
replacement work is bounded by
`50 * St.vNext + 10000 * ((adhSize(St) + 1) * m + adhSize(St) + ‖torso(t)‖ + 1)`. -/
theorem replaceNodeWork_le_general {G : HGraph ℕ ℕ} {S St : SBDState}
    (hVA : S.ValidAdh G) {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (hn_le : St.nodeNext ≤ 2 * (S.torsoHGraph t).edges.card + 1)
    (hte_le : St.teNext ≤ 2 * (S.torsoHGraph t).edges.card + 1) :
    replaceNodeWork S St ≤
      50 * St.vNext + 10000 * ((hVAt.valid.toSBD.adhSize + 1) * (S.torsoHGraph t).edges.card +
        hVAt.valid.toSBD.adhSize + (S.torsoHGraph t).size + 1) := by
  classical
  have hV := hVA.valid
  have hVt := hVAt.valid
  wr_set m := (S.torsoHGraph t).edges.card
  wr_set a := hVt.toSBD.adhSize
  -- 1. `sumIntEdgeAdh St St.teNext ≤ (2 * m + 1) * a`
  have hsumAdh : ∀ k ≤ St.teNext, sumIntEdgeAdh St k ≤ k * a := by
    intro k hk
    induction k with
    | zero => simp [sumIntEdgeAdh]
    | succ k ih =>
      unfold sumIntEdgeAdh
      split_ifs with h
      · have hact : St.isActiveTE k := ⟨h.1, h.2.1, h.2.2.1⟩
        have hv := hVt.te_valid k hact
        have hsll := hVt.adh_sll k hact
        have hlen_le : St.teAdhLen.getD k 0 ≤ a := by
          rw [← hsll.2.1, ← List.length_map (f := fun s => St.aVert.getD s 0),
            ← List.toFinset_card_of_nodup hsll.2.2.1, hVAt.adh_eq k hact]
          wr_set u : St.ActiveNode := ⟨St.hNode.getD (2 * k) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩
          wr_set v : St.ActiveNode := ⟨St.hNode.getD (2 * k + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩
          have hadj : St.activeTree.Adj u v := ⟨fun heq => hv.2.2.2.2.1 (congrArg Subtype.val heq), k, hact, Or.inl ⟨rfl, rfl⟩⟩
          exact hVt.toSBD.card_adh_le_adhSize hadj
        have := ih (by wr_omega)
        calc sumIntEdgeAdh St k + St.teAdhLen.getD k 0 ≤ k * a + a := Nat.add_le_add this hlen_le
          _ = (k + 1) * a := by ring
      · exact le_trans (ih (by wr_omega)) (Nat.mul_le_mul_right a (by wr_omega))
  have hsumAdh_bound : sumIntEdgeAdh St St.teNext ≤ (2 * m + 1) * a :=
    le_trans (hsumAdh St.teNext le_rfl) (Nat.mul_le_mul_right a hte_le)
  -- 2. `sumLeafInc S St St.nodeNext ≤ 2 * (S.torsoHGraph t).size`
  have hhintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hleaf_term : ∀ l < St.nodeNext, St.nActive.getD l 0 = 1 → St.nIsLeaf.getD l 0 = 1 →
      (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card +
        (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card ≤
      2 * ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
    intro l hl ha hl1
    have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, ha⟩).1.mp hl1
    have heU : St.nLeafEdge.getD l 0 ∈ S.torsoEdgeSet t := hVt.leaf_mem ⟨l, hl_cap, ha⟩ hld
    have h1 : (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card = ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
      rw [SBDState.torsoHGraph_inc_of_mem heU]
    have hlopp := leaf_opp_internal hVt hhintEx ⟨hl, ha, hl1⟩
    wr_set hV_ := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
    wr_set v : St.ActiveNode := ⟨St.hNode.getD hV_ 0, lt_of_lt_of_le hlopp.2.2.2.2.2.2.2.2.1 hVt.nodeNext_le, hlopp.2.2.2.2.2.2.2.2.2.1⟩
    have hv_deg : 2 ≤ St.activeTree.degree v := hVt.deg_ge2_of_isLeaf_zero v hlopp.2.2.2.2.2.2.2.2.2.2.1
    have hhV_mem : hV_ ∈ St.nodeHalfEdges v.1 := hlopp.2.2.2.2.2.2.2.2.2.2.2.2
    have haSt := hVt.arena_edge_of_half v hv_deg hV_ hhV_mem
    have hinjSt : Set.InjOn (fun lv => St.vGlob.getD lv 0) (St.hg.toHGraph.inc (St.hTorsoE.getD hV_ 0)) := by
      intro x hx y hy hxy
      exact hVt.arena_vGlob_inj v hv_deg x
        (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hV_, hhV_mem, rfl⟩), hx⟩)
        y (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hV_, hhV_mem, rfl⟩), hy⟩) hxy
    have hteV := (((hVt.node_dll v.1 v.2.1 v.2.2).2.2.1 hV_).mp hhV_mem).1.1
    have hvV := hVt.te_valid _ hteV
    have hactV := ((hVt.node_dll v.1 v.2.1 v.2.2).2.2.1 hV_).mp hhV_mem
    have hne_lv : (⟨l, hl_cap, ha⟩ : St.ActiveNode) ≠ v := fun h => by
      have h0 := congrArg Subtype.val h; dsimp only [v] at h0; have h1 := hlopp.2.2.2.2.2.2.2.2.2.2.1; rw [← h0] at h1; wr_omega
    have hepsV : (St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0 = l ∧ St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0 = v.1) ∨
        (St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0 = v.1 ∧ St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0 = l) := by
      rcases hactV.1.2 with c | c
      · right; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2,
          by rw [← hvV.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]⟩
      · left; exact ⟨by rw [← hvV.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1],
          (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2⟩
    have hadj_lv : St.activeTree.Adj ⟨l, hl_cap, ha⟩ v := ⟨hne_lv, _, hteV, hepsV⟩
    have h2 : (St.hg.toHGraph.inc (St.hTorsoE.getD hV_ 0)).card ≤ ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
      rw [← Finset.card_image_of_injOn hinjSt, haSt.2.2, hVAt.adh_eq _ hteV]
      have hsym : (hVt.toSBD).adh ⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩
          ⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ =
          (hVt.toSBD).adh ⟨l, hl_cap, ha⟩ v := by
        rcases hepsV with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · congr 1 <;> exact Subtype.ext (by assumption)
        · have h1' : (⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩ : St.ActiveNode) = v := Subtype.ext h0
          have h2' : (⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ : St.ActiveNode) = ⟨l, hl_cap, ha⟩ := Subtype.ext h1
          rw [h1', h2']; exact (hVt.toSBD).adh_symm hadj_lv
      rw [hsym]; unfold SuperbranchDecomp.adh
      rw [SuperbranchDecomp.edgeSide_leaf (hVt.toSBD) hld hadj_lv]
      apply Finset.card_le_card; intro x hx
      obtain ⟨e', he', _, hx'⟩ := (HGraph.mem_bd.mp hx).1
      rw [Finset.mem_singleton.mp he'] at hx'; exact hx'
    wr_omega
  have hsumLeaf_eq : ∀ k, sumLeafInc S St k =
      ∑ l ∈ Finset.range k,
        if St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1 then
          (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card +
          (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card
        else 0 := by
    intro k; induction k with
    | zero => simp [sumLeafInc]
    | succ k ih => rw [Finset.sum_range_succ, sumLeafInc, ih]
  have hsumLeaf_bound : sumLeafInc S St St.nodeNext ≤ 2 * (S.torsoHGraph t).size := by
    rw [hsumLeaf_eq]
    wr_set Lset := (Finset.range St.nodeNext).filter fun l => St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1
    calc ∑ l ∈ Finset.range St.nodeNext,
          (if St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1 then
            (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card +
            (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card
           else 0)
        = ∑ l ∈ Lset, ((S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card +
            (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ l ∈ Lset, 2 * ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hl
          exact hleaf_term l hl.1 hl.2.1 hl.2.2
      _ = 2 * ∑ l ∈ Lset, ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := (Finset.mul_sum ..).symm
      _ ≤ 2 * ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card := by
          refine Nat.mul_le_mul_left 2 ?_
          have hinj : Set.InjOn (fun l => St.nLeafEdge.getD l 0) Lset := by
            intro l₁ hl₁ l₂ hl₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
            have hd1 := (hVt.leaf_flag ⟨l₁, lt_of_lt_of_le hl₁.1 hVt.nodeNext_le, hl₁.2.1⟩).1.mp hl₁.2.2
            have hd2 := (hVt.leaf_flag ⟨l₂, lt_of_lt_of_le hl₂.1 hVt.nodeNext_le, hl₂.2.1⟩).1.mp hl₂.2.2
            exact congrArg Subtype.val (hVt.leaf_inj _ _ hd1 hd2 heq)
          have hsub : Lset.image (fun l => St.nLeafEdge.getD l 0) ⊆ (S.torsoHGraph t).edges := by
            intro e he
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
            rw [Finset.mem_filter, Finset.mem_range] at hl
            exact hVt.leaf_mem ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩
              ((hVt.leaf_flag ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩).1.mp hl.2.2)
          rw [← Finset.sum_image (f := fun e => ((S.torsoHGraph t).inc e).card) (fun a ha b hb => hinj ha hb)]
          exact Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 * (S.torsoHGraph t).size := by
          apply Nat.mul_le_mul_left; unfold HGraph.size; wr_omega
  -- 3. Sum of `(St.nDeg[x] + 1)` over internal nodes of `St` is `≤ 4 * m`!
  have hsumDeg_bound : (∑ x ∈ Finset.range St.nodeNext,
      if St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 then St.nDeg.getD x 0 + 1 else 0) ≤ 4 * m := by
    wr_set Iset := (Finset.range St.nodeNext).filter fun x => St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0
    rw [← Finset.sum_filter]
    have hdeg_inst : ∀ (x : St.ActiveNode) (i1 i2 : Fintype (St.activeTree.neighborSet x)),
        @SimpleGraph.degree _ St.activeTree x i1 = @SimpleGraph.degree _ St.activeTree x i2 :=
      fun x i1 i2 => congrArg (@SimpleGraph.degree _ St.activeTree x) (Subsingleton.elim i1 i2)
    have hmap_sum : ∑ x ∈ Iset, (St.nDeg.getD x 0 + 1) ≤ ∑ x ∈ hVt.toSBD.internals, (hVt.toSBD.tree.degree x + 1) := by
      let embed : (x : ℕ) → x ∈ Iset → St.ActiveNode := fun x hx =>
        ⟨x, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hx).1) hVt.nodeNext_le,
         (Finset.mem_filter.mp hx).2.1⟩
      have hsub_int : Iset.attach.image (fun x => embed x.1 x.2) ⊆ hVt.toSBD.internals := by
        intro y hy
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hVt.deg_ge2_of_isLeaf_zero (embed x hx) (Finset.mem_filter.mp hx).2.2 using 1
        exact hdeg_inst (embed x hx) _ _
      have hle := Finset.sum_le_sum_of_subset (f := fun x : St.ActiveNode => hVt.toSBD.tree.degree x + 1) hsub_int
      have heq_img : ∑ y ∈ Iset.attach.image (fun x => embed x.1 x.2), (hVt.toSBD.tree.degree y + 1) =
          ∑ x ∈ Iset, (St.nDeg.getD x 0 + 1) := by
        rw [Finset.sum_image (fun ⟨a, ha⟩ _ ⟨b, hb⟩ _ h => Subtype.ext (congrArg (fun z : St.ActiveNode => z.1) h))]
        rw [← Finset.sum_attach Iset (fun x => St.nDeg.getD x 0 + 1)]
        refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
        congr 1
        exact (hdeg_inst (embed x hx) _ _).trans (hVt.nDeg_eq_degree (embed x hx)).symm
      rw [← heq_img]; exact hle
    have hd_le : ∑ x ∈ hVt.toSBD.internals, hVt.toSBD.tree.degree x ≤ 3 * m := hVt.toSBD.sum_degree_internals_le
    have hcard_int : hVt.toSBD.internals.card ≤ m := by
      have h3 : 3 * hVt.toSBD.internals.card ≤ ∑ x ∈ hVt.toSBD.internals, hVt.toSBD.tree.degree x := by
        calc 3 * hVt.toSBD.internals.card = ∑ _x ∈ hVt.toSBD.internals, 3 := by simp [Nat.mul_comm]
          _ ≤ ∑ x ∈ hVt.toSBD.internals, hVt.toSBD.tree.degree x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx2 : 2 ≤ hVt.toSBD.tree.degree x := (Finset.mem_filter.mp hx).2
            rcases hVt.supercubic x with hle1 | hge3
            · exfalso
              have hle1' : hVt.toSBD.tree.degree x ≤ 1 := by
                convert hle1 using 1; exact hdeg_inst x _ _
              wr_omega
            · convert hge3 using 1; exact hdeg_inst x _ _
      wr_omega
    calc ∑ x ∈ Iset, (St.nDeg.getD x 0 + 1)
        ≤ ∑ x ∈ hVt.toSBD.internals, (hVt.toSBD.tree.degree x + 1) := hmap_sum
      _ = (∑ x ∈ hVt.toSBD.internals, hVt.toSBD.tree.degree x) + hVt.toSBD.internals.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 * m + m := Nat.add_le_add hd_le hcard_int
      _ = 4 * m := by ring
  unfold replaceNodeWork
  have h2 : 600 * sumIntEdgeAdh St St.teNext ≤ 1200 * a * m + 600 * a := by
    have : 600 * ((2 * m + 1) * a) = 1200 * a * m + 600 * a := by ring
    wr_nlinarith only [hsumAdh_bound, this]
  have h3 : 250 * sumLeafInc S St St.nodeNext ≤ 500 * (S.torsoHGraph t).size := by wr_omega
  wr_nlinarith only [hn_le, hte_le, h2, h3, hsumDeg_bound]

/-! ## Main Lemma 4.5 refinement specification and proof for `sbdRefineBySet` -/

/-- Per-target work of `sbdRefineBySet` for Main Lemma 4.5. -/
def tangleUnbrRefineItemWork (I : RefineBySetIn) (j : ℕ) : ℕ :=
  if hj : j < I.targets.length then
    if hjr : j < I.refs.length then
      let t := I.targets[j]'hj
      let St := (I.refs[j]'hjr).2
      50 * St.vNext + 10000 * ((I.k + 1) * (I.S0.torsoHGraph t).edges.card + I.k +
        (I.S0.torsoHGraph t).size + 1) + 50
    else 0
  else 0

/-- Remaining Main Lemma 4.5 refinement work over indices `i ≤ j < I.targets.length`. -/
def tangleUnbrRefineRemWork (I : RefineBySetIn) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico i I.targets.length, tangleUnbrRefineItemWork I j

lemma tangleUnbrRefineRemWork_step (I : RefineBySetIn) {i : ℕ} (hi : i < I.targets.length) :
    tangleUnbrRefineRemWork I i = tangleUnbrRefineItemWork I i + tangleUnbrRefineRemWork I (i + 1) := by
  unfold tangleUnbrRefineRemWork
  rw [← Finset.sum_eq_sum_Ico_succ_bot hi]

/-- The capacities of `S` are those of `I.S0`, and each counter of `S` plus the part of the
refinements at indices `≥ i` is at most the counter of `I.S0` plus all the refinements. -/
def RefineGrowthAt (I : RefineBySetIn) (i : ℕ) (S : SBDState) : Prop :=
  let sV := refSuffixSum I.refs (fun St => St.vNext)
  let sN := refSuffixSum I.refs (fun St => countIntNodes St St.nodeNext)
  let sTE := refSuffixSum I.refs (fun St => countIntEdges St St.teNext)
  let sA := refSuffixSum I.refs (fun St => sumIntEdgeAdh St St.teNext)
  let sE := refSuffixSum I.refs (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext)
  let sI := refSuffixSum I.refs (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext)
  S.capN = I.S0.capN ∧ S.capTE = I.S0.capTE ∧ S.capA = I.S0.capA ∧
  S.hg.capV = I.S0.hg.capV ∧ S.hg.capE = I.S0.hg.capE ∧ S.hg.capI = I.S0.hg.capI ∧
  S.nodeNext + sN i ≤ I.S0.nodeNext + sN 0 ∧
  S.teNext + sTE i ≤ I.S0.teNext + sTE 0 ∧
  S.adhNext + sA i ≤ I.S0.adhNext + sA 0 ∧
  S.vNext + sV i ≤ I.S0.vNext + sV 0 ∧
  S.hg.edgeNext + sE i ≤ I.S0.hg.edgeNext + sE 0 ∧
  S.hg.incNext + sI i ≤ I.S0.hg.incNext + sI 0 ∧
  S.hg.numEdges + 2 * sTE i ≤ I.S0.hg.numEdges + 2 * sTE 0 ∧
  S.hg.totalInc + sI i ≤ I.S0.hg.totalInc + sI 0

/-- **The growth of the store** in the refinement pass: the capacities are those of `I.S0`, and
each counter grew by at most the sum over the refinements of its part. -/
def RefineGrowth (I : RefineBySetIn) (S : SBDState) : Prop :=
  let sV := refSuffixSum I.refs (fun St => St.vNext) 0
  let sN := refSuffixSum I.refs (fun St => countIntNodes St St.nodeNext) 0
  let sTE := refSuffixSum I.refs (fun St => countIntEdges St St.teNext) 0
  let sA := refSuffixSum I.refs (fun St => sumIntEdgeAdh St St.teNext) 0
  let sE := refSuffixSum I.refs (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) 0
  let sI := refSuffixSum I.refs
    (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext) 0
  S.capN = I.S0.capN ∧ S.capTE = I.S0.capTE ∧ S.capA = I.S0.capA ∧
  S.hg.capV = I.S0.hg.capV ∧ S.hg.capE = I.S0.hg.capE ∧ S.hg.capI = I.S0.hg.capI ∧
  S.nodeNext ≤ I.S0.nodeNext + sN ∧ S.teNext ≤ I.S0.teNext + sTE ∧
  S.adhNext ≤ I.S0.adhNext + sA ∧ S.vNext ≤ I.S0.vNext + sV ∧
  S.hg.edgeNext ≤ I.S0.hg.edgeNext + sE ∧ S.hg.incNext ≤ I.S0.hg.incNext + sI ∧
  S.hg.numEdges ≤ I.S0.hg.numEdges + 2 * sTE ∧ S.hg.totalInc ≤ I.S0.hg.totalInc + sI

lemma refSuffixSum_length (refs : List (SBDLayout × SBDState)) (f : SBDState → ℕ) :
    refSuffixSum refs f refs.length = 0 := by
  simp [refSuffixSum]

lemma RefineGrowthAt.init (I : RefineBySetIn) : RefineGrowthAt I 0 I.S0 := by
  unfold RefineGrowthAt
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    le_rfl⟩

lemma RefineGrowthAt.final {I : RefineBySetIn} {S : SBDState}
    (h : RefineGrowthAt I I.refs.length S) : RefineGrowth I S := by
  unfold RefineGrowthAt at h
  unfold RefineGrowth
  simp only [refSuffixSum_length, Nat.add_zero, Nat.mul_zero] at h
  exact h

/-- Specification of `sbdRefineBySet` for **Korhonen, Main Lemma 4.5**:
refines every active internal node of `I.S0` by a doubly-well-linked, `kTangle`-tangle-unbreakable
decomposition of its torso, preserving `AllIntSepMixedKWL G _ kTangle` and making every
internal torso of the final decomposition `kTangle`-tangle-unbreakable! -/
def tangleUnbrRefineSpec (w kTangle : ℕ) : Spec (RefineBySetIn × ℕ × ℕ) where
  pre := fun (I, gmP, capVG) args =>
    ⨆ (tP : ℕ) (rP : ℕ) (nmP : ℕ) (qBufP : ℕ),
      ⌜args = [I.L.descP, tP, rP, I.targets.length, nmP, qBufP] ∧
        I.refs.length = I.targets.length ∧
        I.targets.Nodup ∧
        (∃ hVA0 : I.S0.ValidAdh I.G,
          I.S0.AllIntSepMixedKWL I.G hVA0.1 kTangle ∧
          (∀ u : I.S0.ActiveNode, 2 ≤ I.S0.activeTree.degree u → u.1 ∈ I.targets) ∧
          (∀ u : I.S0.ActiveNode, I.S0.AtMostOneNonWLNbr I.G hVA0.1 u)) ∧
        (∀ (j : ℕ) (hj : j < I.targets.length) (hjr : j < I.refs.length),
          let t := I.targets[j]'hj
          let St := (I.refs[j]'hjr).2
          let Lt := (I.refs[j]'hjr).1
          (∃ (ht_cap : t < I.S0.capN) (ht_act : I.S0.nActive.getD t 0 = 1),
            2 ≤ I.S0.activeTree.degree ⟨t, ht_cap, ht_act⟩) ∧
          (∃ (hVAt : St.ValidAdh (I.S0.torsoHGraph t)),
            St.AllIntSepDWL (I.S0.torsoHGraph t) hVAt.1 (2 * kTangle) ∧
            (∀ x : St.ActiveNode, 2 ≤ St.activeTree.degree x →
              (hVAt.1.toSBD.torso x).IsTangleUnbreakable kTangle) ∧
            hVAt.1.toSBD.adhSize ≤ I.k ∧
            St.nodeNext ≤ 2 * (I.S0.torsoHGraph t).edges.card + 1 ∧
            St.teNext ≤ 2 * (I.S0.torsoHGraph t).edges.card + 1) ∧
          (∀ v < St.vNext, St.vGlob.getD v 0 < I.S0.vNext) ∧
          St.nodeNext ≤ I.nodeMap0.length ∧
          countIntNodes St St.nodeNext ≤ I.qBuf0.length ∧
          sumIntEdgeAdh St St.teNext + 1 < 2 ^ w ∧
          sumLeafDstInc St St.nodeNext + 1 < 2 ^ w ∧
          Lt.AddrsOk St w ∧ Lt.gMarkP = gmP ∧ St.capVG = capVG) ∧
        RefineHeadroom I w 0 I.S0 ∧
        1 < 2 ^ w ∧ I.targets.length < 2 ^ w ∧
        I.L.AddrsOk I.S0 w ∧
        tP + I.targets.length < 2 ^ w ∧ rP + I.refs.length < 2 ^ w ∧
        nmP + I.nodeMap0.length < 2 ^ w ∧ qBufP + I.qBuf0.length < 2 ^ w⌝ *
      sbdAssn I.L I.S0 * sbdListAssnNoG I.refs *
      Assn.list tP I.targets * Assn.list rP (I.refs.map fun p => p.1.descP) *
      Assn.list nmP I.nodeMap0 * Assn.list qBufP I.qBuf0 * Assn.list gmP (List.replicate capVG 0)
  post := fun (I, gmP, capVG) args r =>
    ⨆ (tP : ℕ) (rP : ℕ) (nmP : ℕ) (qBufP : ℕ) (S' : SBDState) (nodeMap' : List ℕ) (qBuf' : List ℕ),
      ⌜args = [I.L.descP, tP, rP, I.targets.length, nmP, qBufP] ∧ r = 0 ∧
        nodeMap'.length = I.nodeMap0.length ∧ qBuf'.length = I.qBuf0.length ∧
        (∃ hVA' : S'.ValidAdh I.G,
          S'.AllIntSepMixedKWL I.G hVA'.1 kTangle ∧
          (∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
            (hVA'.1.toSBD.torso z).IsTangleUnbreakable kTangle) ∧
          (∀ hVA0 : I.S0.ValidAdh I.G,
            hVA'.1.toSBD.adhSize ≤ max hVA0.1.toSBD.adhSize I.k)) ∧
        I.L.AddrsOk S' w ∧ RefineGrowth I S'⌝ *
      sbdAssn I.L S' * sbdListAssnNoG I.refs *
      Assn.list tP I.targets * Assn.list rP (I.refs.map fun p => p.1.descP) *
      Assn.list nmP nodeMap' * Assn.list qBufP qBuf' * Assn.list gmP (List.replicate capVG 0)

/-- Loop invariant for `sbdRefineBySet` in Main Lemma 4.5 after processing indices `< i`. -/
private structure TangleRefineInv (I : RefineBySetIn) (w kTangle i : ℕ)
    (S : SBDState) (nm qB : List ℕ) : Prop where
  hi : i ≤ I.targets.length
  nmLen : nm.length = I.nodeMap0.length
  qLen : qB.length = I.qBuf0.length
  vNext_ge : I.S0.vNext ≤ S.vNext
  validAdh : S.ValidAdh I.G
  mixedKWL : S.AllIntSepMixedKWL I.G validAdh.1 kTangle
  oneNonWL : ∀ (j : ℕ) (hj : j < I.targets.length), i ≤ j →
    ∀ u : S.ActiveNode, u.1 = I.targets[j]'hj → S.AtMostOneNonWLNbr I.G validAdh.1 u
  tangleUnbr : ∀ z : S.ActiveNode, 2 ≤ S.activeTree.degree z →
    (∀ (j : ℕ) (hj : j < I.targets.length), i ≤ j → z.1 ≠ I.targets[j]'hj) →
    (validAdh.1.toSBD.torso z).IsTangleUnbreakable kTangle
  adh_le : ∀ (hVA0 : I.S0.ValidAdh I.G) (hVA : S.ValidAdh I.G),
    hVA.valid.toSBD.adhSize ≤ max hVA0.valid.toSBD.adhSize I.k
  rem_targets : ∀ (j : ℕ) (hj : j < I.targets.length), i ≤ j →
    let t := I.targets[j]'hj
    (∃ (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1),
      2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩) ∧
    S.torsoHGraph t = I.S0.torsoHGraph t
  headroom : RefineHeadroom I w i S
  addrsOk : I.L.AddrsOk S w
  growth : RefineGrowthAt I i S

/-- Pure step lemma advancing `TangleRefineInv` across one call to `sbdReplaceNode`. -/
private lemma tangleRefineInv_step {I : RefineBySetIn} {w kTangle i : ℕ}
    {Scur Sti Snext : SBDState} {nmCur qCur nmNext qNext : List ℕ}
    (hnd : I.targets.Nodup)
    (hi : i < I.targets.length) (hi_r : i < I.refs.length)
    (hSti : Sti = (I.refs[i]'hi_r).2)
    (hinv : TangleRefineInv I w kTangle i Scur nmCur qCur)
    (hVAti : Sti.ValidAdh (Scur.torsoHGraph (I.targets[i]'hi)))
    (hStDWL : Sti.AllIntSepDWL (Scur.torsoHGraph (I.targets[i]'hi)) hVAti.1 (2 * kTangle))
    (hStTU : ∀ x : Sti.ActiveNode, 2 ≤ Sti.activeTree.degree x →
      (hVAti.1.toSBD.torso x).IsTangleUnbreakable kTangle)
    (hadhi_le : hVAti.1.toSBD.adhSize ≤ I.k)
    (hnmN_len : nmNext.length = nmCur.length)
    (hqN_len : qNext.length = qCur.length)
    (hRep : IsReplacedState Scur Sti Snext (I.targets[i]'hi) nmNext)
    (hVAnext : Snext.ValidAdh I.G)
    (hadhN : ∀ (hVA : Scur.ValidAdh I.G) (hVAt : Sti.ValidAdh (Scur.torsoHGraph (I.targets[i]'hi)))
        (hVA' : Snext.ValidAdh I.G),
        hVA'.valid.toSBD.adhSize ≤ max hVA.valid.toSBD.adhSize hVAt.valid.toSBD.adhSize)
    (hhg_eN : Snext.hg.edgeNext = Scur.hg.edgeNext + 2 * countIntEdges Sti Sti.teNext +
        countLeaves Sti Sti.nodeNext)
    (hhg_iN : Snext.hg.incNext = Scur.hg.incNext + 2 * sumIntEdgeAdh Sti Sti.teNext +
        sumLeafDstInc Sti Sti.nodeNext)
    (hhg_nE : Snext.hg.numEdges = Scur.hg.numEdges + 2 * countIntEdges Sti Sti.teNext)
    (hhg_tI : Snext.hg.totalInc ≤ Scur.hg.totalInc + 2 * sumIntEdgeAdh Sti Sti.teNext +
        sumLeafDstInc Sti Sti.nodeNext)
    (hhg_vD : ∀ lv < Scur.hg.capV, Snext.hg.vDeg.getD lv 0 ≤
        Scur.hg.vDeg.getD lv 0 + 2 * countIntEdges Sti Sti.teNext + countLeaves Sti Sti.nodeNext)
    (hAdNext : I.L.AddrsOk Snext w) :
    TangleRefineInv I w kTangle (i + 1) Snext nmNext qNext := by
  wr_set ti := I.targets[i]'hi
  have hrem_i := hinv.rem_targets i hi le_rfl
  obtain ⟨ht_cap, ht_act, ht_deg⟩ := hrem_i.1
  have hOneT : Scur.AtMostOneNonWLNbr I.G hinv.validAdh.1 ⟨ti, ht_cap, ht_act⟩ :=
    hinv.oneNonWL i hi le_rfl ⟨ti, ht_cap, ht_act⟩ rfl
  have hTr := isReplacedState_transfer_main45 hinv.validAdh ht_cap ht_act ht_deg
    hVAti hRep hVAnext hinv.mixedKWL hOneT hStDWL hStTU
  have hsV := refSuffixSum_step I.refs (fun St => St.vNext) hi_r
  have hsN := refSuffixSum_step I.refs (fun St => countIntNodes St St.nodeNext) hi_r
  have hsTE := refSuffixSum_step I.refs (fun St => countIntEdges St St.teNext) hi_r
  have hsA := refSuffixSum_step I.refs (fun St => sumIntEdgeAdh St St.teNext) hi_r
  have hsE := refSuffixSum_step I.refs (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) hi_r
  have hsI := refSuffixSum_step I.refs (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext) hi_r
  have hHRi := hinv.headroom
  dsimp only [RefineHeadroom] at hHRi hsV hsN hsTE hsA hsE hsI
  rw [← hSti] at hsV hsN hsTE hsA hsE hsI
  refine ⟨by wr_omega, hnmN_len.trans hinv.nmLen, hqN_len.trans hinv.qLen,
    by rw [hRep.vNext_eq]; have := hinv.vNext_ge; wr_omega,
    hVAnext, hTr.1, ?_, ?_, ?_, ?_, ?_, hAdNext, ?_⟩
  · -- `oneNonWL` for remaining targets `j ≥ i + 1`.
    intro j hj hij u' hu'
    have hrem_j := hinv.rem_targets j hj (by wr_omega)
    obtain ⟨hj_cap, hj_act, _⟩ := hrem_j.1
    have hne_jt : I.targets[j]'hj ≠ ti := fun heq => by
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) heq)
      dsimp only at this; wr_omega
    let u : Scur.ActiveNode := ⟨I.targets[j]'hj, hj_cap, hj_act⟩
    exact hTr.2.1 u hne_jt u' hu' (hinv.oneNonWL j hj (by wr_omega) u rfl)
  · -- `tangleUnbr` for all active internal nodes not in `targets[i+1..]`.
    intro z hz hnot
    rcases hTr.2.2 z hz with ⟨u, hune, hueq, hudeg, htu⟩ | htu
    · refine htu (hinv.tangleUnbr u hudeg fun j hj hij => ?_)
      by_cases hji : j = i
      · subst hji; exact hune
      · rw [hueq]; exact hnot j hj (by wr_omega)
    · exact htu
  · -- `adh_le`
    intro hVA0' hVA'
    have h1 := hadhN hinv.validAdh hVAti hVA'
    have h2 := hinv.adh_le hVA0' hinv.validAdh
    wr_omega
  · -- `rem_targets`
    intro j hj hij
    have hrem_j := hinv.rem_targets j hj (by wr_omega)
    obtain ⟨hj_cap, hj_act, hj_deg⟩ := hrem_j.1
    have hne_jt : I.targets[j]'hj ≠ ti := fun heq => by
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) heq)
      dsimp only at this; wr_omega
    have hj_lt := hinv.validAdh.valid.active_lt _ hj_cap hj_act
    have hj_old := hRep.node_old _ hj_lt hne_jt
    have hj_cap' : I.targets[j]'hj < Snext.capN := hRep.caps.1.symm ▸ hj_cap
    have hj_act' : Snext.nActive.getD (I.targets[j]'hj) 0 = 1 := hj_old.1.trans hj_act
    have hj_deg' : 2 ≤ Snext.activeTree.degree ⟨I.targets[j]'hj, hj_cap', hj_act'⟩ := by
      rw [← hVAnext.valid.nDeg_eq_degree ⟨I.targets[j]'hj, hj_cap', hj_act'⟩]
      dsimp only; rw [hj_old.2.2.2.1]
      rw [hinv.validAdh.valid.nDeg_eq_degree ⟨I.targets[j]'hj, hj_cap, hj_act⟩]
      exact hj_deg
    have htorso_eq := isReplacedState_other_torsoHGraph_eq hinv.validAdh.valid
      ht_cap ht_act ht_deg hVAti.valid hRep hj_cap hj_act hne_jt hj_deg
    exact ⟨⟨hj_cap', hj_act', hj_deg'⟩, htorso_eq.trans hrem_j.2⟩
  · -- `headroom`
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hHRi.1; rw [hRep.vNext_eq, hRep.caps.2.2.2.2.1]; wr_omega
    · have := hHRi.2.1; rw [hRep.nodeNext_eq, hRep.caps.1]; wr_omega
    · have := hHRi.2.2.1; rw [hRep.teNext_eq, hRep.caps.2.1]; wr_omega
    · have := hHRi.2.2.2.1; rw [hRep.adhNext_eq, hRep.caps.2.2.1]; wr_omega
    · have := hHRi.2.2.2.2.1; rw [hhg_eN, hRep.caps.2.2.2.2.2.1]; wr_omega
    · have := hHRi.2.2.2.2.2.1; rw [hhg_iN, hRep.caps.2.2.2.2.2.2]; wr_omega
    · have := hHRi.2.2.2.2.2.2.1; rw [hhg_nE]; wr_omega
    · have := hHRi.2.2.2.2.2.2.2.1; have := hhg_tI; wr_omega
    · intro lv hlv
      rw [hRep.caps.2.2.2.2.1] at hlv
      have h1 := hhg_vD lv hlv
      have h2 := hHRi.2.2.2.2.2.2.2.2.1 lv hlv
      wr_omega
    · have := hHRi.2.2.2.2.2.2.2.2.2; rw [hRep.teNext_eq]; wr_omega
  · -- `growth`
    have hG := hinv.growth
    dsimp only [RefineGrowthAt] at hG ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hG
    obtain ⟨c1, c2, c3, _, c5, c6, c7⟩ := hRep.caps
    refine ⟨c1.trans g1, c2.trans g2, c3.trans g3, c5.trans g4, c6.trans g5, c7.trans g6,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRep.nodeNext_eq]; wr_omega
    · rw [hRep.teNext_eq]; wr_omega
    · rw [hRep.adhNext_eq]; wr_omega
    · rw [hRep.vNext_eq]; wr_omega
    · rw [hhg_eN]; wr_omega
    · rw [hhg_iN]; wr_omega
    · rw [hhg_nE]; wr_omega
    · wr_omega

/-- **Main Lemma 4.5 refinement pass**: the `sbdRefineBySet` program refines every
internal node using `sbdReplaceNode_meets` and establishes
both `AllIntSepMixedKWL G _ kTangle` and `kTangle`-tangle-unbreakability of all internal torsos. -/
theorem tangleUnbrRefine_meets {w kTangle : ℕ} {p : Program} {f replaceNodeP : ℕ}
    (hp : p.procs[f]? = some (sbdRefineBySet replaceNodeP))
    (hRN : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tangleUnbrRefineSpec w kTangle).withCost fun x _ =>
      tangleUnbrRefineRemWork x.1 0 + 40) := by
  sep_enter ⟨I, gmP, capVG⟩ with hlen hnd hInit hall hHR h1W hcntW hAd0 htP hrP hnmP hqP
  obtain ⟨hVA0, hMix0, hAllInT, hOne0⟩ := hInit
  sep_step -- i := 0
  sep_while (fun (q : ℕ × SBDState × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, tP, rP, I.targets.length, nmP, qBufP, q.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      TangleRefineInv I w kTangle q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      tangleUnbrRefineRemWork I q.1 + 20,
      [sbdAssn I.L q.2.1, sbdListAssnNoG I.refs, Assn.list tP I.targets,
       Assn.list rP (I.refs.map fun p => p.1.descP),
       Assn.list nmP q.2.2.1, Assn.list qBufP q.2.2.2.1,
       Assn.list gmP (List.replicate capVG 0)]⟩ : SInv))
    (fun q => I.targets.length - q.1)
    from (0, I.S0, I.nodeMap0, I.qBuf0, 0, 0, 0)
    with ⟨i, Scur, nmCur, qCur, t_r, st_r, rNew_r⟩
  · have hi_r : i < I.refs.length := by wr_omega
    have hi_rm : i < (I.refs.map fun p => p.1.descP).length := by simp [hi_r]
    have hA_r : rP + (I.refs.map fun p => p.1.descP).length < 2 ^ w := by simp [hrP]
    sep_step -- t := mem[targetsP + i]
    try subst t
    sep_step -- stDescP := mem[refsP + i]
    have hrm_get : (I.refs.map fun p => p.1.descP)[i]'hi_rm = (I.refs[i]'hi_r).1.descP := by simp
    rw [hrm_get] at *
    try subst stDescP
    have hsV := refSuffixSum_step I.refs (fun St => St.vNext) hi_r
    have hsN := refSuffixSum_step I.refs (fun St => countIntNodes St St.nodeNext) hi_r
    have hsTE := refSuffixSum_step I.refs (fun St => countIntEdges St St.teNext) hi_r
    have hsA := refSuffixSum_step I.refs (fun St => sumIntEdgeAdh St St.teNext) hi_r
    have hsE := refSuffixSum_step I.refs (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) hi_r
    have hsI := refSuffixSum_step I.refs (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext) hi_r
    wr_set ti := I.targets[i]'hcond
    wr_set Lti := (I.refs[i]'hi_r).1
    wr_set Sti := (I.refs[i]'hi_r).2
    have hinfo := hall i hcond hi_r
    have hrem_i := hinv.rem_targets i hcond le_rfl
    obtain ⟨hVAti, hStDWL0, hStTU0, hadhi_le, hn_i, hte_i⟩ := hinfo.2.1
    have hVAti_cur : Sti.ValidAdh (Scur.torsoHGraph ti) := by rw [hrem_i.2]; exact hVAti
    have hStDWL_cur : Sti.AllIntSepDWL (Scur.torsoHGraph ti) hVAti_cur.1 (2 * kTangle) := by
      have key : ∀ {H H' : HGraph ℕ ℕ} (_ : H = H') (a : Sti.ValidAdh H) (b : Sti.ValidAdh H'),
          Sti.AllIntSepDWL H' b.1 (2 * kTangle) → Sti.AllIntSepDWL H a.1 (2 * kTangle) := by
        intro H H' hH a b hb; subst hH; exact hb
      exact key hrem_i.2 hVAti_cur hVAti hStDWL0
    have hStTU_cur : ∀ x : Sti.ActiveNode, 2 ≤ Sti.activeTree.degree x →
        (hVAti_cur.1.toSBD.torso x).IsTangleUnbreakable kTangle := by
      have key : ∀ {H H' : HGraph ℕ ℕ} (_ : H = H') (a : Sti.ValidAdh H) (b : Sti.ValidAdh H'),
          (∀ x : Sti.ActiveNode, 2 ≤ Sti.activeTree.degree x → (b.1.toSBD.torso x).IsTangleUnbreakable kTangle) →
          (∀ x : Sti.ActiveNode, 2 ≤ Sti.activeTree.degree x → (a.1.toSBD.torso x).IsTangleUnbreakable kTangle) := by
        intro H H' hH a b hb; subst hH; exact hb
      exact key hrem_i.2 hVAti_cur hVAti hStTU0
    have hadh_i : hVAti_cur.1.toSBD.adhSize ≤ I.k := by
      have key : ∀ {H H' : HGraph ℕ ℕ} (_ : H = H') (a : Sti.ValidAdh H) (b : Sti.ValidAdh H'),
          a.1.toSBD.adhSize = b.1.toSBD.adhSize := by
        intro H H' hH a b; subst hH; rfl
      exact (key hrem_i.2 hVAti_cur hVAti).trans_le hadhi_le
    sep_apply sbdListAssnNoG_split I.refs hi_r
    have hgi : Lti.gMarkP = gmP := hinfo.2.2.2.2.2.2.2.2.1
    have hci : Sti.capVG = capVG := hinfo.2.2.2.2.2.2.2.2.2
    have hzi : Sti.gMark = List.replicate Sti.capVG 0 := hVAti.1.gMark_zero
    sep_apply (sbdAssn_eq_noG_shared hgi hzi hci).symm
    let Istep : ReplaceNodeIn := ⟨I.L, Lti, I.G, Scur, Sti, ti, nmCur, qCur⟩
    have hHRi := hinv.headroom
    have q1 : Scur.ValidAdh I.G := hinv.validAdh
    have q2 : ∃ (ht_cap : ti < Scur.capN) (ht_act : Scur.nActive.getD ti 0 = 1),
        2 ≤ Scur.activeTree.degree ⟨ti, ht_cap, ht_act⟩ := hrem_i.1
    have q3 : ∀ v < Sti.vNext, Sti.vGlob.getD v 0 < Scur.vNext := fun v hv =>
      lt_of_lt_of_le (hinfo.2.2.1 v hv) hinv.vNext_ge
    have q4 : Sti.nodeNext ≤ nmCur.length := by rw [hinv.nmLen]; exact hinfo.2.2.2.1
    have q5 : countIntNodes Sti Sti.nodeNext ≤ qCur.length := by
      rw [hinv.qLen]; exact hinfo.2.2.2.2.1
    dsimp only [RefineHeadroom] at hHRi hsV hsN hsTE hsA hsE hsI
    have q6 : Scur.vNext + Sti.vNext ≤ Scur.hg.capV := by have := hHRi.1; wr_omega
    have q7 : Scur.nodeNext + countIntNodes Sti Sti.nodeNext ≤ Scur.capN := by
      have := hHRi.2.1; wr_omega
    have q8 : Scur.teNext + countIntEdges Sti Sti.teNext ≤ Scur.capTE := by
      have := hHRi.2.2.1; wr_omega
    have q9 : Scur.adhNext + sumIntEdgeAdh Sti Sti.teNext ≤ Scur.capA := by
      have := hHRi.2.2.2.1; wr_omega
    have q10 : Scur.hg.edgeNext + 2 * countIntEdges Sti Sti.teNext + countLeaves Sti Sti.nodeNext ≤
        Scur.hg.capE := by have := hHRi.2.2.2.2.1; wr_omega
    have q11 : Scur.hg.incNext + 2 * sumIntEdgeAdh Sti Sti.teNext + sumLeafDstInc Sti Sti.nodeNext ≤
        Scur.hg.capI := by have := hHRi.2.2.2.2.2.1; wr_omega
    have q12 : Scur.hg.numEdges + 2 * countIntEdges Sti Sti.teNext + 1 < 2 ^ w := by
      have := hHRi.2.2.2.2.2.2.1; wr_omega
    have q13 : Scur.hg.totalInc + 2 * sumIntEdgeAdh Sti Sti.teNext + sumLeafDstInc Sti Sti.nodeNext <
        2 ^ w := by have := hHRi.2.2.2.2.2.2.2.1; wr_omega
    have q14 : ∀ lv < Scur.hg.capV, Scur.hg.vDeg.getD lv 0 + 2 * countIntEdges Sti Sti.teNext +
        countLeaves Sti Sti.nodeNext + 1 < 2 ^ w := by
      intro lv hlv; have := hHRi.2.2.2.2.2.2.2.2.1 lv hlv; wr_omega
    have q15 : 2 * (Scur.teNext + countIntEdges Sti Sti.teNext) < 2 ^ w := by
      have := hHRi.2.2.2.2.2.2.2.2.2; wr_omega
    have q16 : sumIntEdgeAdh Sti Sti.teNext + 1 < 2 ^ w := hinfo.2.2.2.2.2.1
    have q17 : sumLeafDstInc Sti Sti.nodeNext + 1 < 2 ^ w := hinfo.2.2.2.2.2.2.1
    have q18 : I.L.AddrsOk Scur w := hinv.addrsOk
    have q19 : Lti.AddrsOk Sti w := hinfo.2.2.2.2.2.2.2.1
    have q20 : nmP + nmCur.length < 2 ^ w := by rw [hinv.nmLen]; exact hnmP
    have q21 : qBufP + qCur.length < 2 ^ w := by rw [hinv.qLen]; exact hqP
    have hdesc : (I.refs.map fun p => p.1.descP)[i]'hi_rm = Istep.Lt.descP := by simp [Istep, Lti]
    sep_step from Istep
    clear q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21
    sep_apply (sbdAssn_eq_noG_shared hgi hzi hci)
    sep_apply (sbdListAssnNoG_split I.refs hi_r).symm
    have hinv' : TangleRefineInv I w kTangle (i + 1) S' nodeMap' qBuf' :=
      tangleRefineInv_step hnd hcond hi_r rfl hinv hVAti_cur hStDWL_cur hStTU_cur hadh_i
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
    sep_step -- i := i + 1
    have hstep_w := tangleUnbrRefineRemWork_step I hcond
    have hitem_w : tangleUnbrRefineItemWork I i =
        50 * Sti.vNext + 10000 * ((I.k + 1) * (I.S0.torsoHGraph ti).edges.card + I.k +
          (I.S0.torsoHGraph ti).size + 1) + 50 := by
      unfold tangleUnbrRefineItemWork; rw [dite_eq_left hcond, dite_eq_left hi_r]
    obtain ⟨ht_cap, ht_act, ht_deg⟩ := hrem_i.1
    have hWorkLe := replaceNodeWork_le_general hinv.validAdh ht_cap ht_act ht_deg hVAti_cur
      (by rw [hrem_i.2]; exact hn_i) (by rw [hrem_i.2]; exact hte_i)
    have hcard_eq : (Scur.torsoHGraph ti).edges.card = (I.S0.torsoHGraph ti).edges.card :=
      congrArg (fun H => H.edges.card) hrem_i.2
    have hmul : (hVAti_cur.valid.toSBD.adhSize + 1) * (Scur.torsoHGraph ti).edges.card ≤
        (I.k + 1) * (I.S0.torsoHGraph ti).edges.card := by
      rw [hcard_eq]; exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hadh_i 1)
    have hsz : (Scur.torsoHGraph ti).size = (I.S0.torsoHGraph ti).size :=
      congrArg HGraph.size hrem_i.2
    dsimp only [Istep, ti, Sti] at hWorkLe hmul hsz hitem_w ⊢
    wr_omega
  · sep_run
    · exact hinv.nmLen
    · exact hinv.qLen
    · exact ⟨hinv.validAdh, hinv.mixedKWL,
        fun z hz => hinv.tangleUnbr z hz (fun j hj hij => by wr_omega),
        fun hVA0' => hinv.adh_le hVA0' hinv.validAdh⟩
    · exact hinv.addrsOk
    · have hi_eq : i = I.refs.length := by have := hinv.hi; wr_omega
      exact (hi_eq ▸ hinv.growth).final
  · refine ⟨Nat.zero_le _, rfl, rfl, le_rfl, hVA0, hMix0,
      fun _ _ _ u _ => hOne0 u,
      fun z hz hnot => ?_,
      fun _ _ => le_max_left _ _,
      fun j hj _ => ⟨(hall j hj (hlen.symm ▸ hj)).1, rfl⟩, hHR, hAd0, RefineGrowthAt.init I⟩
    exfalso
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hAllInT z hz)
    exact hnot j hj (Nat.zero_le j) hjeq.symm

end MinorDecomp
