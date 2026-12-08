module

public import MinorDecomp.Lean.TangleUnbrAlgoMainCollect
public import MinorDecomp.Lean.TangleUnbrAlgoRefine
public import MinorDecomp.Lean.DownWLTurn
import MinorDecomp.Wram.FastArithHook

/-!
# Complete Word-RAM algorithm for Korhonen, Main Lemma 4.5 (`the:highlevel:makektangleunbreakable`)

This file implements and verifies `tangleUnbrMain`, which combines:
1. Phase 1 (`tangleUnbrCollectRun`): run Lemma 11.4 (`connChipDecomp`) on every active internal
   node `t` of `S0` with parameters `(s, k - 1, 2k)`, collecting all target indices and
   doubly-well-linked, `k`-tangle-unbreakable torso decompositions. These share one `gMark` array
   of `capVG` zero words at `gmP`, which the caller gives.
2. Phase 2 (`sbdRefineBySet`, verified via `tangleUnbrRefine_meets`): replace every internal node
   of `S0` in turn using Lemma 8.5 (`sbdReplaceNode`), producing a valid stored superbranch
   decomposition `S'` of `G` whose internal separations are mixed-`k`-well-linked, whose internal
   torsos are `k`-tangle-unbreakable, and whose adhesion size is at most `2k`.

Main results:
* `tangleUnbrMain_meets`: exact correctness and step cost `tangleUnbrMainCost I.S0 I.s I.k`.
* `tangleUnbrMainCost_le`: `tangleUnbrMainCost S0 s k ≤ 2000000000000 * s ^ (67 * k) * (G.size + 1) + 60 * S0.nodeNext + 200`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure helpers, headroom bounds, and cost sums -/

/-- Collapse a proved pure assertion `⌜P⌝` to `1`. -/
private lemma main_pure_eq_one {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  ext h' c'; constructor
  · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨h, rfl, rfl⟩


/-- Mask selecting active internal nodes of `S0`. -/
def mainIntMask (S0 : SBDState) (t : ℕ) : Prop :=
  S0.nActive.getD t 0 = 1 ∧ S0.nIsLeaf.getD t 0 = 0

instance (S0 : SBDState) (t : ℕ) : Decidable (mainIntMask S0 t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Input-only upper bounds on Phase-2 capacities and work, summed over all active internal nodes
of `S0`. -/
def mainRefCapV (S0 : SBDState) (s k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range S0.nodeNext,
    if mainIntMask S0 t then connChipDecompCapV s (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) else 0

def mainRefCapN (S0 : SBDState) : ℕ :=
  ∑ t ∈ Finset.range S0.nodeNext,
    if mainIntMask S0 t then 2 * S0.nDeg.getD t 0 + 1 else 0

def mainRefCapA (S0 : SBDState) (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range S0.nodeNext,
    if mainIntMask S0 t then (2 * S0.nDeg.getD t 0 + 1) * (2 * k) else 0

def mainRefSizeSum (S0 : SBDState) : ℕ :=
  ∑ t ∈ Finset.range S0.nodeNext,
    if mainIntMask S0 t then S0.nSize.getD t 0 else 0

def mainRefCapE (S0 : SBDState) : ℕ := 3 * mainRefCapN S0

def mainRefCapI (S0 : SBDState) (k : ℕ) : ℕ := 2 * mainRefCapA S0 k + mainRefSizeSum S0

def mainRefineWorkBound (S0 : SBDState) (s k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range S0.nodeNext,
    if mainIntMask S0 t then
      50 * connChipDecompCapV s (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) +
      10000 * ((2 * k + 1) * S0.nDeg.getD t 0 + 2 * k + S0.nSize.getD t 0 + 1) + 50
    else 0

/-- A bound on the growth of every counter of the store in Main Lemma 4.5. -/
def mainRefGrowthBound (S0 : SBDState) (s k : ℕ) : ℕ :=
  mainRefCapV S0 s k + mainRefCapE S0 + mainRefCapI S0 k

/-- Total workspace tank required by `tangleUnbrMain`. -/
def tangleUnbrMainSpace (S0 : SBDState) (s k : ℕ) : ℕ :=
  6 * S0.nodeNext + 4 + collectRemSpace S0 s k 0

/-- Exact total step cost bound for `tangleUnbrMain`. -/
def tangleUnbrMainCost (S0 : SBDState) (s k : ℕ) : ℕ :=
  collectRemWork S0 s k 0 + mainRefineWorkBound S0 s k + 200

/-- Every active node of `S0` has degree at most `S0.nodeNext`. -/
private lemma activeNode_degree_le_nodeNext {G : HGraph ℕ ℕ} {S0 : SBDState}
    (hV : S0.Valid G) (u : S0.ActiveNode) :
    S0.activeTree.degree u ≤ S0.nodeNext := by
  classical
  have h1 : S0.activeTree.degree u = (S0.activeTree.neighborFinset u).card :=
    (SimpleGraph.card_neighborFinset_eq_degree (G := S0.activeTree) (v := u)).symm
  rw [h1]
  have hinj : Set.InjOn (fun v : S0.ActiveNode => v.1) (S0.activeTree.neighborFinset u) :=
    fun _ _ _ _ h => Subtype.ext h
  have hsub : (S0.activeTree.neighborFinset u).image (fun v : S0.ActiveNode => v.1) ⊆
      Finset.range S0.nodeNext := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hV.active_lt v.1 v.2.1 v.2.2)
  calc (S0.activeTree.neighborFinset u).card
      = ((S0.activeTree.neighborFinset u).image (fun v : S0.ActiveNode => v.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range S0.nodeNext).card := Finset.card_le_card hsub
    _ = S0.nodeNext := Finset.card_range _

/-- `sumIntEdgeAdh St St.teNext ≤ St.teNext * adhSize(St)`. -/
private lemma sumIntEdgeAdh_le_mul {H : HGraph ℕ ℕ} {St : SBDState} (hVAt : St.ValidAdh H) :
    sumIntEdgeAdh St St.teNext ≤ St.teNext * hVAt.1.toSBD.adhSize := by
  classical
  have hVt := hVAt.1
  wr_set a := hVt.toSBD.adhSize
  have haux : ∀ k ≤ St.teNext, sumIntEdgeAdh St k ≤ k * a := by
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
          let u : St.ActiveNode := ⟨St.hNode.getD (2 * k) 0, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩
          let v : St.ActiveNode := ⟨St.hNode.getD (2 * k + 1) 0, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩
          have hadj : St.activeTree.Adj u v :=
            ⟨fun heq => hv.2.2.2.2.1 (congrArg Subtype.val heq), k, hact, Or.inl ⟨rfl, rfl⟩⟩
          exact hVt.toSBD.card_adh_le_adhSize hadj
        have := ih (by wr_omega)
        calc sumIntEdgeAdh St k + St.teAdhLen.getD k 0 ≤ k * a + a := Nat.add_le_add this hlen_le
          _ = (k + 1) * a := by ring
      · exact le_trans (ih (by wr_omega)) (Nat.mul_le_mul_right a (by wr_omega))
  exact haux St.teNext le_rfl

/-- `sumLeafDstInc St St.nodeNext ≤ (S0.torsoHGraph t).size` for any valid refinement `St` of
`S0.torsoHGraph t`. -/
private lemma sumLeafDstInc_le_torso_size {G : HGraph ℕ ℕ} {S0 St : SBDState}
    (hVA : S0.ValidAdh G) {t : ℕ} (ht_cap : t < S0.capN) (ht_act : S0.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S0.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S0.torsoHGraph t)) :
    sumLeafDstInc St St.nodeNext ≤ (S0.torsoHGraph t).size := by
  classical
  have hVt := hVAt.1
  have hhintEx := exists_int_of_refinement hVA.1 ht_cap ht_act ht_deg hVt
  have hleaf_term : ∀ l < St.nodeNext, St.nActive.getD l 0 = 1 → St.nIsLeaf.getD l 0 = 1 →
      (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card ≤
      ((S0.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
    intro l hl ha hl1
    have hl_cap : l < St.capN := lt_of_lt_of_le hl hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, ha⟩).1.mp hl1
    have hlopp := leaf_opp_internal hVt hhintEx ⟨hl, ha, hl1⟩
    wr_set hV_ := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
    wr_set v : St.ActiveNode := ⟨St.hNode.getD hV_ 0,
      lt_of_lt_of_le hlopp.2.2.2.2.2.2.2.2.1 hVt.nodeNext_le,
      hlopp.2.2.2.2.2.2.2.2.2.1⟩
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
      have h0 := congrArg Subtype.val h; dsimp only [v] at h0
      have h1 := hlopp.2.2.2.2.2.2.2.2.2.2.1; rw [← h0] at h1; wr_omega
    have hepsV : (St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0 = l ∧ St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0 = v.1) ∨
        (St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0 = v.1 ∧ St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0 = l) := by
      rcases hactV.1.2 with c | c
      · right; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2,
          by rw [← hvV.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]⟩
      · left; exact ⟨by rw [← hvV.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1],
          (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2⟩
    have hadj_lv : St.activeTree.Adj ⟨l, hl_cap, ha⟩ v := ⟨hne_lv, _, hteV, hepsV⟩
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
  have hsum_eq : ∀ k, sumLeafDstInc St k =
      ∑ l ∈ Finset.range k,
        if St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1 then
          (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card
        else 0 := by
    intro k; induction k with
    | zero => simp [sumLeafDstInc]
    | succ k ih => rw [Finset.sum_range_succ, sumLeafDstInc, ih]
  rw [hsum_eq]
  wr_set Lset := (Finset.range St.nodeNext).filter fun l => St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1
  calc ∑ l ∈ Finset.range St.nodeNext,
        (if St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1 then
          (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card
         else 0)
      = ∑ l ∈ Lset, (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card := by
        rw [Finset.sum_filter]
    _ ≤ ∑ l ∈ Lset, ((S0.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hl
        exact hleaf_term l hl.1 hl.2.1 hl.2.2
    _ ≤ ∑ e ∈ (S0.torsoHGraph t).edges, ((S0.torsoHGraph t).inc e).card := by
        have hinj : Set.InjOn (fun l => St.nLeafEdge.getD l 0) Lset := by
          intro l₁ hl₁ l₂ hl₂ heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
          have hd1 := (hVt.leaf_flag ⟨l₁, lt_of_lt_of_le hl₁.1 hVt.nodeNext_le, hl₁.2.1⟩).1.mp hl₁.2.2
          have hd2 := (hVt.leaf_flag ⟨l₂, lt_of_lt_of_le hl₂.1 hVt.nodeNext_le, hl₂.2.1⟩).1.mp hl₂.2.2
          exact congrArg Subtype.val (hVt.leaf_inj _ _ hd1 hd2 heq)
        have hsub : Lset.image (fun l => St.nLeafEdge.getD l 0) ⊆ (S0.torsoHGraph t).edges := by
          intro e he
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
          rw [Finset.mem_filter, Finset.mem_range] at hl
          exact hVt.leaf_mem ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩
            ((hVt.leaf_flag ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩).1.mp hl.2.2)
        rw [← Finset.sum_image (f := fun e => ((S0.torsoHGraph t).inc e).card) (fun a ha b hb => hinj ha hb)]
        exact Finset.sum_le_sum_of_subset hsub
    _ ≤ (S0.torsoHGraph t).size := by unfold HGraph.size; wr_omega

/-- Generic sum bound comparing a `refSuffixSum` (or indexed sum over `targets`/`refs`) to the
corresponding sum over all active internal nodes in `Finset.range S0.nodeNext`. -/
private lemma indexed_sum_le_range_sum {S0 : SBDState}
    {targets : List ℕ} {refs : List (SBDLayout × SBDState)}
    (hlen : refs.length = targets.length) (hnd : targets.Nodup)
    (htok : ∀ t ∈ targets, t < S0.nodeNext ∧ mainIntMask S0 t)
    (f : ℕ → SBDState → ℕ) (g : ℕ → ℕ)
    (hle : ∀ (j : ℕ) (hj : j < targets.length) (hjr : j < refs.length),
      f (targets[j]'hj) (refs[j]'hjr).2 ≤ g (targets[j]'hj)) :
    (∑ j ∈ Finset.Ico 0 targets.length,
      if hj : j < targets.length then
        if hjr : j < refs.length then f (targets[j]'hj) (refs[j]'hjr).2 else 0
      else 0) ≤
    ∑ t ∈ Finset.range S0.nodeNext, if mainIntMask S0 t then g t else 0 := by
  have h1 : (∑ j ∈ Finset.Ico 0 targets.length,
      if hj : j < targets.length then
        if hjr : j < refs.length then f (targets[j]'hj) (refs[j]'hjr).2 else 0
      else 0) ≤
      ∑ j ∈ Finset.range targets.length,
        if hj : j < targets.length then g (targets[j]'hj) else 0 := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < targets.length := Finset.mem_range.mp hj
    have hjr : j < refs.length := hlen.symm ▸ hjlt
    rw [dite_eq_left hjlt, dite_eq_left hjr, dite_eq_left hjlt]
    exact hle j hjlt hjr
  have h2 : (∑ j ∈ Finset.range targets.length,
      if hj : j < targets.length then g (targets[j]'hj) else 0) =
      ∑ t ∈ targets.toFinset, g t := by
    rw [← Finset.sum_fin_eq_sum_range (fun j : Fin targets.length => g (targets[j.1]'j.2))]
    have hinj : Function.Injective (fun j : Fin targets.length => targets[j.1]'j.2) :=
      List.nodup_iff_injective_getElem.mp hnd
    have himg : Finset.univ.image (fun j : Fin targets.length => targets[j.1]'j.2) = targets.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨j, rfl⟩; exact List.getElem_mem j.2
      · intro hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨i, hi⟩, rfl⟩
    rw [← himg, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hsub : targets.toFinset ⊆ (Finset.range S0.nodeNext).filter (mainIntMask S0) := by
    intro t ht
    have hmem := List.mem_toFinset.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (htok t hmem).1, (htok t hmem).2⟩
  calc _ ≤ ∑ t ∈ targets.toFinset, g t := h2 ▸ h1
    _ ≤ ∑ t ∈ (Finset.range S0.nodeNext).filter (mainIntMask S0), g t := Finset.sum_le_sum_of_subset hsub
    _ = ∑ t ∈ Finset.range S0.nodeNext, if mainIntMask S0 t then g t else 0 := Finset.sum_filter ..

private lemma refSuffixSum_zero_eq (refs : List (SBDLayout × SBDState)) (f : SBDState → ℕ)
    {n : ℕ} (hlen : refs.length = n) :
    refSuffixSum refs f 0 =
      ∑ j ∈ Finset.Ico 0 n,
        if _hj : j < n then if hjr : j < refs.length then f (refs[j]'hjr).2 else 0 else 0 := by
  unfold refSuffixSum
  rw [List.drop_zero, Nat.Ico_zero_eq_range]
  subst hlen
  induction refs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
    rw [Nat.add_comm]
    congr 1
    rw [ih]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < rest.length := Finset.mem_range.mp hj
    have hjlt' : j + 1 < rest.length + 1 := Nat.succ_lt_succ hjlt
    simp [hjlt, hjlt']

/-! ## Top-level Main Lemma 4.5 program: `tangleUnbrMain` -/

/-- **Korhonen, Main Lemma 4.5 (`the:highlevel:makektangleunbreakable`)**:
given a stored superbranch decomposition `sbdDescP` of `G`, the address `gmP` of a shared array of
`capVG` zero words, `s`, `k`, and a zeroed
workspace tank at `workP`, refine every active internal torso via Lemma 11.4 (`collectRunP`) and
Lemma 8.6 (`refineP`), producing a valid stored superbranch decomposition of `G` whose internal
separations are mixed-`k`-well-linked, whose internal torsos are `k`-tangle-unbreakable, and whose
adhesion size is at most `2k`. -/
wram_def tangleUnbrMain (collectRunP refineP : ℕ) (sbdDescP, gmP, s, k, workP) {
  hdrP := mem[sbdDescP]
  nodeNext := mem[hdrP]
  targetsP := workP
  refsP := targetsP + nodeNext
  outResP := refsP + nodeNext
  nodeMapP := outResP + 2
  mapLen := 2 * nodeNext + 1
  qBufP := nodeMapP + mapLen
  decompWorkP := qBufP + mapLen
  count := collectRunP(sbdDescP, gmP, s, k, decompWorkP, targetsP, refsP, outResP)
  z := refineP(sbdDescP, targetsP, refsP, count, nodeMapP, qBufP)
  return 0
}

/-! ## Specification and correctness of `tangleUnbrMain` -/

/-- Input bundle for **Korhonen, Main Lemma 4.5**. -/
structure TangleUnbrMainIn where
  L : SBDLayout
  G : HGraph ℕ ℕ
  S0 : SBDState
  s : ℕ
  k : ℕ
  capVG : ℕ
  gmP : ℕ
  totalTank : ℕ

/-- Bundled precondition for **Korhonen, Main Lemma 4.5**, containing Korhonen's exact four
mathematical hypotheses (`AllIntSepMixedKWL`, `AtMostOneNonWLNbr`, `(s, k)`-unbreakable torsos,
`adhSize ≤ 2k`) together with input-only capacity headroom and word-size bounds. -/
structure TangleUnbrMainOk (w : ℕ) (I : TangleUnbrMainIn) (workP : ℕ) : Prop where
  hVA0 : I.S0.ValidAdh I.G
  hk1 : 1 ≤ I.k
  hks : I.k ≤ I.s
  hMix0 : I.S0.AllIntSepMixedKWL I.G hVA0.1 I.k
  hOne0 : ∀ u : I.S0.ActiveNode, I.S0.AtMostOneNonWLNbr I.G hVA0.1 u
  hUnbr : ∀ u : I.S0.ActiveNode, 2 ≤ I.S0.activeTree.degree u →
    (I.S0.torsoHGraph u.1).IsUnbreakable I.s I.k
  hAdh0 : hVA0.1.toSBD.adhSize ≤ 2 * I.k
  -- Input-only headroom for Phase 2 refinement in `I.S0`
  hCapV : I.S0.vNext + mainRefCapV I.S0 I.s I.k ≤ I.S0.hg.capV
  hCapN : I.S0.nodeNext + mainRefCapN I.S0 ≤ I.S0.capN
  hCapTE : I.S0.teNext + mainRefCapN I.S0 ≤ I.S0.capTE
  hCapA : I.S0.adhNext + mainRefCapA I.S0 I.k ≤ I.S0.capA
  hCapE : I.S0.hg.edgeNext + mainRefCapE I.S0 ≤ I.S0.hg.capE
  hCapI : I.S0.hg.incNext + mainRefCapI I.S0 I.k ≤ I.S0.hg.capI
  hNumE : I.S0.hg.numEdges + 2 * mainRefCapN I.S0 + 1 < 2 ^ w
  hTotI : I.S0.hg.totalInc + mainRefCapI I.S0 I.k + 1 < 2 ^ w
  hVDeg : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + mainRefCapE I.S0 + 1 < 2 ^ w
  h2TE : 2 * (I.S0.teNext + mainRefCapN I.S0) < 2 ^ w
  -- Workspace tank and word-fit bounds
  hCapVG : I.S0.hg.capV ≤ I.capVG
  hAddrs0 : I.L.AddrsOk I.S0 w
  hTankLen : tangleUnbrMainSpace I.S0 I.s I.k ≤ I.totalTank
  hWorkAddr : workP + I.totalTank + 2 < 2 ^ w
  hGeomFit : (I.s + (I.k - 1) + 4) * connChipSeedStride I.s (I.k - 1) (2 * I.k) + 2 < 2 ^ w
  h2kW : 2 * I.k < 2 ^ w
  h28 : 28 < 2 ^ w
  hGmW : I.gmP + I.capVG < 2 ^ w

/-- Specification of **Korhonen, Main Lemma 4.5 (`the:highlevel:makektangleunbreakable`)**. -/
def tangleUnbrMainSpec (w : ℕ) : Spec TangleUnbrMainIn where
  pre := fun I args => ⨆ (workP : ℕ),
    ⌜args = [I.L.descP, I.gmP, I.s, I.k, workP] ∧ TangleUnbrMainOk w I workP⌝ *
    sbdAssn I.L I.S0 * Assn.tank workP I.totalTank * Assn.list I.gmP (List.replicate I.capVG 0)
  post := fun I args res => ⨆ (workP : ℕ) (S' : SBDState),
    ⌜args = [I.L.descP, I.gmP, I.s, I.k, workP] ∧ res = 0 ∧
      (∃ hVA' : S'.ValidAdh I.G,
        S'.AllIntSepMixedKWL I.G hVA'.1 I.k ∧
        (∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
          (hVA'.1.toSBD.torso z).IsTangleUnbreakable I.k) ∧
        hVA'.1.toSBD.adhSize ≤ 2 * I.k) ∧
      SBDState.DwRes I.L w I.S0 (mainRefGrowthBound I.S0 I.s I.k) S'⌝ *
    sbdAssn I.L S' * Assn.list I.gmP (List.replicate I.capVG 0)

/-- Pure bridge: derive all `tangleUnbrRefineSpec` preconditions and the Phase-2 work bound from
`TangleUnbrMainOk` and the Phase-1 output (`targets`, `refs`). -/
private lemma main_to_refine_ok {w : ℕ} {I : TangleUnbrMainIn} {workP : ℕ}
    (hOk : TangleUnbrMainOk w I workP)
    {targets : List ℕ} {refs : List (SBDLayout × SBDState)}
    (hlen : refs.length = targets.length) (hnd : targets.Nodup)
    (hEnt : ∀ (j : ℕ) (hj : j < targets.length) (hjr : j < refs.length),
      CollectEntryOk w
        ⟨I.L, I.G, I.S0, I.s, I.k, I.capVG, I.gmP, I.totalTank - (6 * I.S0.nodeNext + 4),
          List.replicate I.S0.nodeNext 0, List.replicate I.S0.nodeNext 0⟩
        (targets[j]'hj) (refs[j]'hjr).1 (refs[j]'hjr).2) :
    let nm0 := List.replicate (2 * I.S0.nodeNext + 1) 0
    let Iref : RefineBySetIn := ⟨I.L, I.G, I.S0, 2 * I.k, targets, refs, nm0, nm0⟩
    (∀ (j : ℕ) (hj : j < targets.length) (hjr : j < refs.length),
      let t := targets[j]'hj
      let St := (refs[j]'hjr).2
      let Lt := (refs[j]'hjr).1
      (∃ (ht_cap : t < I.S0.capN) (ht_act : I.S0.nActive.getD t 0 = 1),
        2 ≤ I.S0.activeTree.degree ⟨t, ht_cap, ht_act⟩) ∧
      (∃ (hVAt : St.ValidAdh (I.S0.torsoHGraph t)),
        St.AllIntSepDWL (I.S0.torsoHGraph t) hVAt.1 (2 * I.k) ∧
        (∀ x : St.ActiveNode, 2 ≤ St.activeTree.degree x →
          (hVAt.1.toSBD.torso x).IsTangleUnbreakable I.k) ∧
        hVAt.1.toSBD.adhSize ≤ 2 * I.k ∧
        St.nodeNext ≤ 2 * (I.S0.torsoHGraph t).edges.card + 1 ∧
        St.teNext ≤ 2 * (I.S0.torsoHGraph t).edges.card + 1) ∧
      (∀ v < St.vNext, St.vGlob.getD v 0 < I.S0.vNext) ∧
      St.nodeNext ≤ nm0.length ∧
      countIntNodes St St.nodeNext ≤ nm0.length ∧
      sumIntEdgeAdh St St.teNext + 1 < 2 ^ w ∧
      sumLeafDstInc St St.nodeNext + 1 < 2 ^ w ∧
      Lt.AddrsOk St w ∧ Lt.gMarkP = I.gmP ∧ St.capVG = I.capVG) ∧
    RefineHeadroom Iref w 0 I.S0 ∧
    tangleUnbrRefineRemWork Iref 0 ≤ mainRefineWorkBound I.S0 I.s I.k ∧
    targets.length ≤ I.S0.nodeNext ∧
    (refSuffixSum refs (fun St => St.vNext) 0 ≤ mainRefCapV I.S0 I.s I.k ∧
      refSuffixSum refs (fun St => countIntNodes St St.nodeNext) 0 ≤ mainRefCapN I.S0 ∧
      refSuffixSum refs (fun St => countIntEdges St St.teNext) 0 ≤ mainRefCapN I.S0 ∧
      refSuffixSum refs (fun St => sumIntEdgeAdh St St.teNext) 0 ≤ mainRefCapA I.S0 I.k ∧
      refSuffixSum refs
        (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) 0 ≤
        mainRefCapE I.S0 ∧
      refSuffixSum refs
        (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext) 0 ≤
        mainRefCapI I.S0 I.k) := by
  intro nm0 Iref
  have hV0 := hOk.hVA0.1
  have htok : ∀ t ∈ targets, t < I.S0.nodeNext ∧ mainIntMask I.S0 t := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hE := hEnt j hj (hlen.symm ▸ hj)
    dsimp only [CollectEntryOk] at hE
    obtain ⟨ht_cap, ht_act, ht_deg⟩ := hE.1
    have hlt := hV0.active_lt _ ht_cap ht_act
    have hnl : I.S0.nIsLeaf.getD (targets[j]'hj) 0 = 0 := by
      have hlf := hV0.leaf_flag ⟨targets[j]'hj, ht_cap, ht_act⟩
      rcases hlf.2 with h0 | h1
      · exact h0
      · exfalso; have := hlf.1.mp h1; wr_omega
    exact ⟨hlt, ht_act, hnl⟩
  have hEntryStats : ∀ (j : ℕ) (hj : j < targets.length) (hjr : j < refs.length),
      let t := targets[j]'hj
      let St := (refs[j]'hjr).2
      let m := I.S0.nDeg.getD t 0
      let size0 := I.S0.nSize.getD t 0
      (I.S0.torsoHGraph t).edges.card = m ∧
      (I.S0.torsoHGraph t).size ≤ size0 ∧
      m ≤ I.S0.nodeNext ∧
      St.nodeNext ≤ 2 * m + 1 ∧
      St.teNext ≤ 2 * m + 1 ∧
      sumIntEdgeAdh St St.teNext ≤ (2 * m + 1) * (2 * I.k) ∧
      sumLeafDstInc St St.nodeNext ≤ size0 := by
    intro j hj hjr
    have hE := hEnt j hj hjr
    dsimp only [CollectEntryOk] at hE
    obtain ⟨ht_cap, ht_act, ht_deg⟩ := hE.1
    obtain ⟨hVAt, _, _, hadhLe, hnLe, hteLe⟩ := hE.2.1
    have hcs := torsoHGraph_card_and_size hOk.hVA0 ht_cap ht_act ht_deg
    have hdegEq : I.S0.nDeg.getD (targets[j]'hj) 0 = I.S0.activeTree.degree ⟨targets[j]'hj, ht_cap, ht_act⟩ :=
      hV0.nDeg_eq_degree ⟨targets[j]'hj, ht_cap, ht_act⟩
    have hszEq : I.S0.nSize.getD (targets[j]'hj) 0 = (hV0.toSBD.torso ⟨targets[j]'hj, ht_cap, ht_act⟩).size :=
      SBDState.nSize_eq_torso_size hV0 hOk.hVA0.2 ht_deg
    have hTorsoEdges : (hV0.toSBD.torso ⟨targets[j]'hj, ht_cap, ht_act⟩).edges.card =
        I.S0.activeTree.degree ⟨targets[j]'hj, ht_cap, ht_act⟩ :=
      SimpleGraph.card_neighborFinset_eq_degree (G := I.S0.activeTree) (v := ⟨targets[j]'hj, ht_cap, ht_act⟩)
    have hcardEq : (I.S0.torsoHGraph (targets[j]'hj)).edges.card = I.S0.nDeg.getD (targets[j]'hj) 0 := by
      rw [hcs.1, hTorsoEdges, hdegEq]
    have hszLe : (I.S0.torsoHGraph (targets[j]'hj)).size ≤ I.S0.nSize.getD (targets[j]'hj) 0 := by
      rw [hszEq]; exact hcs.2
    have hmLeN : I.S0.nDeg.getD (targets[j]'hj) 0 ≤ I.S0.nodeNext := by
      rw [hdegEq]; exact activeNode_degree_le_nodeNext hV0 ⟨targets[j]'hj, ht_cap, ht_act⟩
    have hAdhSum : sumIntEdgeAdh (refs[j]'hjr).2 (refs[j]'hjr).2.teNext ≤
        (2 * I.S0.nDeg.getD (targets[j]'hj) 0 + 1) * (2 * I.k) := by
      calc sumIntEdgeAdh (refs[j]'hjr).2 (refs[j]'hjr).2.teNext
          ≤ (refs[j]'hjr).2.teNext * hVAt.1.toSBD.adhSize := sumIntEdgeAdh_le_mul hVAt
        _ ≤ (2 * I.S0.nDeg.getD (targets[j]'hj) 0 + 1) * (2 * I.k) :=
          Nat.mul_le_mul (hcardEq ▸ hteLe) hadhLe
    have hLeafSum : sumLeafDstInc (refs[j]'hjr).2 (refs[j]'hjr).2.nodeNext ≤
        I.S0.nSize.getD (targets[j]'hj) 0 :=
      (sumLeafDstInc_le_torso_size hOk.hVA0 ht_cap ht_act ht_deg hVAt).trans hszLe
    exact ⟨hcardEq, hszLe, hmLeN, hcardEq ▸ hnLe, hcardEq ▸ hteLe, hAdhSum, hLeafSum⟩
  -- Bound the 6 `refSuffixSum`s via `indexed_sum_le_range_sum`.
  have hSumV : refSuffixSum refs (fun St => St.vNext) 0 ≤ mainRefCapV I.S0 I.s I.k := by
    rw [refSuffixSum_zero_eq refs _ hlen]
    exact indexed_sum_le_range_sum hlen hnd htok (fun _ St => St.vNext)
      (fun t => connChipDecompCapV I.s (2 * I.k) (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0))
      (fun j hj hjr => (hEnt j hj hjr).2.2.2.1)
  have hSumN : refSuffixSum refs (fun St => countIntNodes St St.nodeNext) 0 ≤ mainRefCapN I.S0 := by
    rw [refSuffixSum_zero_eq refs _ hlen]
    exact indexed_sum_le_range_sum hlen hnd htok (fun _ St => countIntNodes St St.nodeNext)
      (fun t => 2 * I.S0.nDeg.getD t 0 + 1)
      (fun j hj hjr => (countIntNodes_le _ _).trans (hEntryStats j hj hjr).2.2.2.1)
  have hSumTE : refSuffixSum refs (fun St => countIntEdges St St.teNext) 0 ≤ mainRefCapN I.S0 := by
    rw [refSuffixSum_zero_eq refs _ hlen]
    exact indexed_sum_le_range_sum hlen hnd htok (fun _ St => countIntEdges St St.teNext)
      (fun t => 2 * I.S0.nDeg.getD t 0 + 1)
      (fun j hj hjr => (countIntEdges_le _ _).trans (hEntryStats j hj hjr).2.2.2.2.1)
  have hSumA : refSuffixSum refs (fun St => sumIntEdgeAdh St St.teNext) 0 ≤ mainRefCapA I.S0 I.k := by
    rw [refSuffixSum_zero_eq refs _ hlen]
    exact indexed_sum_le_range_sum hlen hnd htok (fun _ St => sumIntEdgeAdh St St.teNext)
      (fun t => (2 * I.S0.nDeg.getD t 0 + 1) * (2 * I.k))
      (fun j hj hjr => (hEntryStats j hj hjr).2.2.2.2.2.1)
  have hSumE : refSuffixSum refs (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) 0 ≤
      mainRefCapE I.S0 := by
    rw [refSuffixSum_zero_eq refs _ hlen]
    have h3 : (∑ t ∈ Finset.range I.S0.nodeNext,
        if mainIntMask I.S0 t then 3 * (2 * I.S0.nDeg.getD t 0 + 1) else 0) = mainRefCapE I.S0 := by
      unfold mainRefCapE mainRefCapN
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [← h3]
    exact indexed_sum_le_range_sum hlen hnd htok
      (fun _ St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext)
      (fun t => 3 * (2 * I.S0.nDeg.getD t 0 + 1))
      (fun j hj hjr => by
        have h1 := (countIntEdges_le (refs[j]'hjr).2 (refs[j]'hjr).2.teNext).trans (hEntryStats j hj hjr).2.2.2.2.1
        have h2 := (countLeaves_le (refs[j]'hjr).2 (refs[j]'hjr).2.nodeNext).trans (hEntryStats j hj hjr).2.2.2.1
        wr_omega)
  have hSumI : refSuffixSum refs (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext) 0 ≤
      mainRefCapI I.S0 I.k := by
    rw [refSuffixSum_zero_eq refs _ hlen]
    have hEq : (∑ t ∈ Finset.range I.S0.nodeNext,
        if mainIntMask I.S0 t then 2 * ((2 * I.S0.nDeg.getD t 0 + 1) * (2 * I.k)) + I.S0.nSize.getD t 0 else 0) =
        mainRefCapI I.S0 I.k := by
      unfold mainRefCapI mainRefCapA mainRefSizeSum
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [← hEq]
    exact indexed_sum_le_range_sum hlen hnd htok
      (fun _ St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext)
      (fun t => 2 * ((2 * I.S0.nDeg.getD t 0 + 1) * (2 * I.k)) + I.S0.nSize.getD t 0)
      (fun j hj hjr => by
        have h1 := (hEntryStats j hj hjr).2.2.2.2.2.1
        have h2 := (hEntryStats j hj hjr).2.2.2.2.2.2
        wr_omega)
  -- Bound `tangleUnbrRefineRemWork Iref 0 ≤ mainRefineWorkBound I.S0 I.s I.k`.
  have hRefWork : tangleUnbrRefineRemWork Iref 0 ≤ mainRefineWorkBound I.S0 I.s I.k := by
    unfold tangleUnbrRefineRemWork tangleUnbrRefineItemWork mainRefineWorkBound
    dsimp only [Iref]
    exact indexed_sum_le_range_sum hlen hnd htok
      (fun t St => 50 * St.vNext + 10000 * ((2 * I.k + 1) * (I.S0.torsoHGraph t).edges.card + 2 * I.k +
        (I.S0.torsoHGraph t).size + 1) + 50)
      (fun t => 50 * connChipDecompCapV I.s (2 * I.k) (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0) +
        10000 * ((2 * I.k + 1) * I.S0.nDeg.getD t 0 + 2 * I.k + I.S0.nSize.getD t 0 + 1) + 50)
      (fun j hj hjr => by
        have hV := (hEnt j hj hjr).2.2.2.1
        dsimp only at hV
        have hS := hEntryStats j hj hjr
        rw [hS.1]
        have := hS.2.1
        wr_omega)
  -- Bound `targets.length ≤ I.S0.nodeNext`.
  have hTargLe : targets.length ≤ I.S0.nodeNext := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : targets.toFinset ⊆ Finset.range I.S0.nodeNext := fun t ht =>
      Finset.mem_range.mpr (htok t (List.mem_toFinset.mp ht)).1
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  refine ⟨fun j hj hjr => ?_, ?_, hRefWork, hTargLe, hSumV, hSumN, hSumTE, hSumA, hSumE, hSumI⟩
  · have hE := hEnt j hj hjr
    have hS := hEntryStats j hj hjr
    have hMemRange : targets[j]'hj ∈ Finset.range I.S0.nodeNext :=
      Finset.mem_range.mpr (htok _ (List.getElem_mem hj)).1
    have hMask : mainIntMask I.S0 (targets[j]'hj) := (htok _ (List.getElem_mem hj)).2
    have hAdhSingle : sumIntEdgeAdh (refs[j]'hjr).2 (refs[j]'hjr).2.teNext ≤ mainRefCapA I.S0 I.k := by
      have hterm : (2 * I.S0.nDeg.getD (targets[j]'hj) 0 + 1) * (2 * I.k) ≤ mainRefCapA I.S0 I.k := by
        unfold mainRefCapA
        have := Finset.single_le_sum (f := fun t => if mainIntMask I.S0 t then
          (2 * I.S0.nDeg.getD t 0 + 1) * (2 * I.k) else 0) (fun _ _ => Nat.zero_le _) hMemRange
        rw [ite_eq_left hMask] at this; exact this
      exact hS.2.2.2.2.2.1.trans hterm
    have hLeafSingle : sumLeafDstInc (refs[j]'hjr).2 (refs[j]'hjr).2.nodeNext ≤ mainRefSizeSum I.S0 := by
      have hterm : I.S0.nSize.getD (targets[j]'hj) 0 ≤ mainRefSizeSum I.S0 := by
        unfold mainRefSizeSum
        have := Finset.single_le_sum (f := fun t => if mainIntMask I.S0 t then
          I.S0.nSize.getD t 0 else 0) (fun _ _ => Nat.zero_le _) hMemRange
        rw [ite_eq_left hMask] at this; exact this
      exact hS.2.2.2.2.2.2.trans hterm
    refine ⟨hE.1, hE.2.1, hE.2.2.1,
      by simp only [nm0, List.length_replicate]; have := hS.2.2.1; have := hS.2.2.2.1; wr_omega,
      by simp only [nm0, List.length_replicate]; have := countIntNodes_le (refs[j]'hjr).2 (refs[j]'hjr).2.nodeNext;
         have := hS.2.2.1; have := hS.2.2.2.1; wr_omega,
      by have := hOk.hTotI; unfold mainRefCapI at this; wr_omega,
      by have := hOk.hTotI; unfold mainRefCapI at this; wr_omega,
      hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hOk.hCapV; dsimp only [Iref]; wr_omega
    · have := hOk.hCapN; dsimp only [Iref]; wr_omega
    · have := hOk.hCapTE; dsimp only [Iref]; wr_omega
    · have := hOk.hCapA; dsimp only [Iref]; wr_omega
    · have := hOk.hCapE; dsimp only [Iref]; wr_omega
    · have := hOk.hCapI; dsimp only [Iref]; wr_omega
    · have := hOk.hNumE; dsimp only [Iref]; wr_omega
    · have := hOk.hTotI; dsimp only [Iref]; wr_omega
    · intro lv hlv; have := hOk.hVDeg lv hlv; dsimp only [Iref]; wr_omega
    · have := hOk.h2TE; dsimp only [Iref]; wr_omega

/-- Split `sbdAssn` to expose `descP` and `hdrP` for `tangleUnbrMain`. -/
private def mainHdrFrameBox (L : SBDLayout) (S : SBDState) : Assn :=
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S

private lemma sbdAssn_split_mainHdr (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      mainHdrFrameBox L S := by
  unfold sbdAssn mainHdrFrameBox; ac_rfl

/-- Carve the 5 scratch buffers (`targetsP`, `refsP`, `outResP`, `nodeMapP`, `qBufP`) and
remaining `decompWorkP` tank from `Assn.tank workP totalTank`. -/
private lemma main_tank_split (workP nodeNext totalTank : ℕ)
    (hge : 6 * nodeNext + 4 ≤ totalTank) :
    Assn.tank workP totalTank ≤
      Assn.list workP (List.replicate nodeNext 0) *
      Assn.list (workP + nodeNext) (List.replicate nodeNext 0) *
      (workP + nodeNext + nodeNext ↦ 0) *
      (workP + nodeNext + nodeNext + 1 ↦ 0) *
      Assn.list (workP + nodeNext + nodeNext + 2) (List.replicate (2 * nodeNext + 1) 0) *
      Assn.list (workP + nodeNext + nodeNext + 2 + (2 * nodeNext + 1))
        (List.replicate (2 * nodeNext + 1) 0) *
      Assn.tank (workP + nodeNext + nodeNext + 2 + (2 * nodeNext + 1) + (2 * nodeNext + 1))
        (totalTank - (6 * nodeNext + 4)) * Assn.gc := by
  have hEq : totalTank = (6 * nodeNext + 4) + (totalTank - (6 * nodeNext + 4)) := by wr_omega
  have hRep : List.replicate (6 * nodeNext + 4) 0 =
      List.replicate nodeNext 0 ++ List.replicate nodeNext 0 ++ [0, 0] ++
      List.replicate (2 * nodeNext + 1) 0 ++ List.replicate (2 * nodeNext + 1) 0 := by
    have h1 : 6 * nodeNext + 4 = (((nodeNext + nodeNext) + 2) + (2 * nodeNext + 1)) + (2 * nodeNext + 1) := by wr_omega
    rw [h1, List.replicate_add, List.replicate_add, List.replicate_add, List.replicate_add]
    rfl
  calc Assn.tank workP totalTank
      = Assn.tank workP ((6 * nodeNext + 4) + (totalTank - (6 * nodeNext + 4))) := by rw [← hEq]
    _ ≤ Assn.list workP (List.replicate (6 * nodeNext + 4) 0) *
          Assn.tank (workP + (6 * nodeNext + 4)) (totalTank - (6 * nodeNext + 4)) * Assn.gc :=
        tank_split_list workP (6 * nodeNext + 4) (totalTank - (6 * nodeNext + 4))
    _ = _ := by
        rw [hRep]
        simp only [Assn.list_append, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, Assn.list, mul_one]
        have ha1 : workP + (nodeNext + nodeNext + (0 + 1 + 1) + (2 * nodeNext + 1) + (2 * nodeNext + 1)) =
            workP + nodeNext + nodeNext + 2 + (2 * nodeNext + 1) + (2 * nodeNext + 1) := by wr_omega
        have ha2 : workP + (6 * nodeNext + 4) =
            workP + nodeNext + nodeNext + 2 + (2 * nodeNext + 1) + (2 * nodeNext + 1) := by wr_omega
        have ha3 : workP + (nodeNext + nodeNext) = workP + nodeNext + nodeNext := by wr_omega
        have ha4 : workP + (nodeNext + nodeNext + (0 + 1 + 1)) = workP + nodeNext + nodeNext + 2 := by wr_omega
        have ha5 : workP + (nodeNext + nodeNext + (0 + 1 + 1) + (2 * nodeNext + 1)) =
            workP + nodeNext + nodeNext + 2 + (2 * nodeNext + 1) := by wr_omega
        rw [ha2, ha3, ha4, ha5]
        ac_rfl

/-- **Korhonen, Main Lemma 4.5 (`the:highlevel:makektangleunbreakable`)**: exact correctness and
step cost of `tangleUnbrMain`. -/
theorem tangleUnbrMain_meets {w : ℕ} {prog : Program} {f collectRunP refineP : ℕ}
    (hp : prog.procs[f]? = some (tangleUnbrMain collectRunP refineP))
    (hcollect : Meets w prog collectRunP ((tangleUnbrCollectRunSpec w).withCost fun I _ =>
      collectRemWork I.S0 I.s I.k 0 + 80))
    (hrefine : ∀ kTangle, Meets w prog refineP ((tangleUnbrRefineSpec w kTangle).withCost fun x _ =>
      tangleUnbrRefineRemWork x.1 0 + 40)) :
    Meets w prog f ((tangleUnbrMainSpec w).withCost fun I _ =>
      tangleUnbrMainCost I.S0 I.s I.k) := by
  sep_enter I with hOk
  have hAd := hOk.hAddrs0
  have hDescLen : I.L.descList.length = 23 := rfl
  have hDescW : I.L.descP + I.L.descList.length < 2 ^ w := hAd.descP
  have hHdrLen : [I.S0.nodeNext, I.S0.teNext, I.S0.adhNext, I.S0.vNext, I.S0.root].length = 5 := rfl
  have hHdrW : I.L.hdrP + 5 < 2 ^ w := hAd.hdrP
  have hPre6 : 6 * I.S0.nodeNext + 4 ≤ I.totalTank := by
    have := hOk.hTankLen; unfold tangleUnbrMainSpace at this; wr_omega
  have hWorkW := hOk.hWorkAddr
  -- Load `hdrP` and `nodeNext`, then re-pack `sbdAssn`.
  sep_apply sbdAssn_split_mainHdr I.L I.S0
  sep_step
  change hdrP = I.L.hdrP at hhdrP; rcases hhdrP with rfl
  sep_step
  change nodeNext = I.S0.nodeNext at hnodeNext; rcases hnodeNext with rfl
  sep_apply (sbdAssn_split_mainHdr I.L I.S0).symm
  clear hDescLen hDescW hHdrLen hHdrW
  -- Compute pointers `targetsP, refsP, outResP, nodeMapP, mapLen, qBufP, decompWorkP`.
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Carve the scratch buffers from `Assn.tank workP I.totalTank`.
  sep_apply main_tank_split workP I.S0.nodeNext I.totalTank hPre6
  -- Phase 1: call `collectRunP`.
  let targetsP := workP
  let refsP := workP + I.S0.nodeNext
  let outResP := workP + I.S0.nodeNext + I.S0.nodeNext
  let nodeMapP := workP + I.S0.nodeNext + I.S0.nodeNext + 2
  let qBufP := workP + I.S0.nodeNext + I.S0.nodeNext + 2 + (2 * I.S0.nodeNext + 1)
  let decompWorkP := workP + I.S0.nodeNext + I.S0.nodeNext + 2 + (2 * I.S0.nodeNext + 1) + (2 * I.S0.nodeNext + 1)
  let remTank := I.totalTank - (6 * I.S0.nodeNext + 4)
  let Icol : TangleUnbrCollectIn :=
    ⟨I.L, I.G, I.S0, I.s, I.k, I.capVG, I.gmP, remTank,
     List.replicate I.S0.nodeNext 0, List.replicate I.S0.nodeNext 0⟩
  have hColOk : TangleUnbrCollectOk w Icol decompWorkP targetsP refsP outResP :=
    { hVA0 := hOk.hVA0
      hk1 := hOk.hk1
      hks := hOk.hks
      hAdh0 := hOk.hAdh0
      hUnbr := hOk.hUnbr
      hCapVG := hOk.hCapVG
      hAddrs0 := hOk.hAddrs0
      htBufLen := List.length_replicate
      hrBufLen := List.length_replicate
      hTankLen := by have := hOk.hTankLen; unfold tangleUnbrMainSpace at this; dsimp only [Icol, remTank]; wr_omega
      hWorkAddr := by dsimp only [Icol, decompWorkP, remTank]; wr_omega
      hTargAddr := by dsimp only [Icol, targetsP]; wr_omega
      hRefAddr := by dsimp only [Icol, refsP]; wr_omega
      hOutAddr := by dsimp only [Icol, outResP]; wr_omega
      hGeomFit := hOk.hGeomFit
      h2kW := hOk.h2kW
      h28 := hOk.h28
      hGmW := hOk.hGmW }
  try subst mapLen
  sep_step from Icol with hlen hnd hCov hEnt
  -- Phase 2: call `refineP` with `hrefine I.k`.
  have href := hrefine I.k
  have hBridge := main_to_refine_ok hOk hlen hnd hEnt
  let nm0 := List.replicate (2 * I.S0.nodeNext + 1) 0
  let Iref : RefineBySetIn := ⟨I.L, I.G, I.S0, 2 * I.k, targets, refs, nm0, nm0⟩
  have hTargLenW : targets.length < 2 ^ w := by have := hBridge.2.2.2; wr_omega
  have hTargAddr' : targetsP + targets.length < 2 ^ w := by have := hBridge.2.2.2; dsimp only [targetsP]; wr_omega
  have hRefAddr' : refsP + refs.length < 2 ^ w := by have := hBridge.2.2.2; dsimp only [refsP]; wr_omega
  have hNmAddr' : nodeMapP + nm0.length < 2 ^ w := by simp only [nm0, List.length_replicate, nodeMapP]; wr_omega
  have hQAddr' : qBufP + nm0.length < 2 ^ w := by simp only [nm0, List.length_replicate, qBufP]; wr_omega
  have h1W : 1 < 2 ^ w := by have := hOk.h28; wr_omega
  have hInitRef : ∃ hVA0 : Iref.S0.ValidAdh Iref.G,
      Iref.S0.AllIntSepMixedKWL Iref.G hVA0.1 I.k ∧
      (∀ u : Iref.S0.ActiveNode, 2 ≤ Iref.S0.activeTree.degree u → u.1 ∈ Iref.targets) ∧
      (∀ u : Iref.S0.ActiveNode, Iref.S0.AtMostOneNonWLNbr Iref.G hVA0.1 u) :=
    ⟨hOk.hVA0, hOk.hMix0, hCov, hOk.hOne0⟩
  have hAllRef := hBridge.1
  have hHRRef := hBridge.2.1
  sep_step from (Iref, I.gmP, I.capVG) with hnm' hq' hFinRef hAd' hGrow
  -- Discard collected refinement stores and scratch arrays into `Assn.gc`, return `0`.
  sep_apply (sbdListAssnNoG_noDebt refs).le_gc
  sep_apply (Assn.noDebt_list targetsP targets).le_gc
  sep_apply (Assn.noDebt_list refsP (refs.map fun p => p.1.descP)).le_gc
  sep_apply (Assn.noDebt_list nodeMapP nodeMap').le_gc
  sep_apply (Assn.noDebt_list qBufP qBuf').le_gc
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  dsimp only [Spec.withCost, tangleUnbrMainSpec, Expr.size, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of workP (Assn.le_iSup_of S' le_rfl)) le_rfl)
  have hPostFact : ∃ hVA' : S'.ValidAdh I.G,
      S'.AllIntSepMixedKWL I.G hVA'.1 I.k ∧
      (∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
        (hVA'.1.toSBD.torso z).IsTangleUnbreakable I.k) ∧
      hVA'.1.toSBD.adhSize ≤ 2 * I.k := by
    obtain ⟨hVA', hMix', hTU', hAdhMax⟩ := hFinRef
    have hLe := hAdhMax hOk.hVA0
    dsimp only [Iref] at hLe
    have hAdh0 := hOk.hAdh0
    exact ⟨hVA', hMix', hTU', by wr_omega⟩
  have hDw : SBDState.DwRes I.L w I.S0 (mainRefGrowthBound I.S0 I.s I.k) S' := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hGrow
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hBridge.2.2.2.2
    dsimp only [Iref] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
    have hU : mainRefGrowthBound I.S0 I.s I.k =
        mainRefCapV I.S0 I.s I.k + 3 * mainRefCapN I.S0 + mainRefCapI I.S0 I.k := rfl
    have hAI : mainRefCapA I.S0 I.k ≤ mainRefCapI I.S0 I.k := by unfold mainRefCapI; wr_omega
    have hE3 : mainRefCapE I.S0 = 3 * mainRefCapN I.S0 := rfl
    exact ⟨hAd', g2, g3, g4, g5, g6, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, g1⟩
  rw [main_pure_eq_one ⟨rfl, rfl, hPostFact, hDw⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm ($ _)]
  refine Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc ?_)
  have hRW := hBridge.2.2.1
  unfold tangleUnbrMainCost
  dsimp only [Icol, Iref, nm0] at hRW ⊢
  wr_omega

/-! ## Korhonen's `s^{O(k)} (‖G‖ + 1)` asymptotic running-time bound -/

/-- For `1 ≤ k ≤ s` and `m ≤ size0`, `connChipDecompCapV s (2 * k) m size0 ≤ 50 * s ^ (6 * k) * (size0 + 1)`. -/
lemma connChipDecompCapV_le_torso {s k m size0 : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) (hm : m ≤ size0) :
    connChipDecompCapV s (2 * k) m size0 ≤ 50 * s ^ (6 * k) * (size0 + 1) := by
  unfold connChipDecompCapV
  by_cases hs : s = 1
  · have hk : k = 1 := by wr_omega
    subst hs; subst hk
    simp only [one_pow, Nat.mul_one]
    have h1 : 2 * (3 * (1 + 1) ^ (2 * 1) * (2 * 1)) = 48 := by decide
    rw [h1]
    wr_nlinarith only [hm]
  · have hs2 : 2 ≤ s := by wr_omega
    have hbase : s + 1 ≤ s ^ 2 := by wr_nlinarith only [hs2]
    have h1 : (s + 1) ^ (2 * k) ≤ s ^ (4 * k) := by
      calc (s + 1) ^ (2 * k) ≤ (s ^ 2) ^ (2 * k) := Nat.pow_le_pow_left hbase (2 * k)
        _ = s ^ (2 * (2 * k)) := (pow_mul s 2 (2 * k)).symm
        _ = s ^ (4 * k) := by congr 1; ring
    have h2 : 2 * k ≤ s ^ (2 * k) :=
      (le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hs2 (2 * k))
    have h3 : 2 * (3 * (s + 1) ^ (2 * k) * (2 * k)) ≤ 6 * s ^ (6 * k) := by
      calc 2 * (3 * (s + 1) ^ (2 * k) * (2 * k))
          = 6 * ((s + 1) ^ (2 * k) * (2 * k)) := by ring
        _ ≤ 6 * (s ^ (4 * k) * s ^ (2 * k)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 h2)
        _ = 6 * s ^ (4 * k + 2 * k) := by rw [← pow_add]
        _ = 6 * s ^ (6 * k) := by congr 2; ring
    have h4 : m * (2 * (3 * (s + 1) ^ (2 * k) * (2 * k))) ≤ size0 * (6 * s ^ (6 * k)) :=
      Nat.mul_le_mul hm h3
    have hP : 1 ≤ s ^ (6 * k) := Nat.one_le_pow _ _ (by wr_omega)
    wr_nlinarith only [h4, hP]

/-- **Korhonen, Main Lemma 4.5 running-time bound**:
`tangleUnbrMainCost S0 s k ≤ 2000000000000 * s ^ (67 * k) * (G.size + 1) + 60 * S0.nodeNext + 200`. -/
theorem tangleUnbrMainCost_le {G : HGraph ℕ ℕ} {S0 : SBDState} {s k : ℕ}
    (hVA0 : S0.ValidAdh G) (hk1 : 1 ≤ k) (hks : k ≤ s)
    (hAdh0 : hVA0.1.toSBD.adhSize ≤ 2 * k) :
    tangleUnbrMainCost S0 s k ≤
      2000000000000 * s ^ (67 * k) * (G.size + 1) + 100 * S0.nodeNext + 200 := by
  classical
  have hV0 := hVA0.1
  wr_set Iset := (Finset.range S0.nodeNext).filter (mainIntMask S0)
  have hdeg_inst : ∀ (x : S0.ActiveNode) (i1 i2 : Fintype (S0.activeTree.neighborSet x)),
      @SimpleGraph.degree _ S0.activeTree x i1 = @SimpleGraph.degree _ S0.activeTree x i2 :=
    fun x i1 i2 => congrArg (@SimpleGraph.degree _ S0.activeTree x) (Subsingleton.elim i1 i2)
  -- Per-node cost bound for active internal nodes `t ∈ Iset`.
  have hItemLe : ∀ t ∈ Iset,
      connChipDecompCost s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) +
      (50 * connChipDecompCapV s (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) +
        10000 * ((2 * k + 1) * S0.nDeg.getD t 0 + 2 * k + S0.nSize.getD t 0 + 1) + 50) ≤
      100001000000 * s ^ (66 * k) * (S0.nSize.getD t 0 + 1) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    have ht_cap : t < S0.capN := lt_of_lt_of_le ht.1 hV0.nodeNext_le
    have ht_deg : 2 ≤ S0.activeTree.degree ⟨t, ht_cap, ht.2.1⟩ :=
      hV0.deg_ge2_of_isLeaf_zero ⟨t, ht_cap, ht.2.1⟩ ht.2.2
    have hcs := torsoHGraph_card_and_size hVA0 ht_cap ht.2.1 ht_deg
    have hdegEq : S0.nDeg.getD t 0 = S0.activeTree.degree ⟨t, ht_cap, ht.2.1⟩ :=
      hV0.nDeg_eq_degree ⟨t, ht_cap, ht.2.1⟩
    have hszEq : S0.nSize.getD t 0 = (hV0.toSBD.torso ⟨t, ht_cap, ht.2.1⟩).size :=
      SBDState.nSize_eq_torso_size hV0 hVA0.2 ht_deg
    have hTorsoEdges : (hV0.toSBD.torso ⟨t, ht_cap, ht.2.1⟩).edges.card =
        S0.activeTree.degree ⟨t, ht_cap, ht.2.1⟩ :=
      SimpleGraph.card_neighborFinset_eq_degree (G := S0.activeTree) (v := ⟨t, ht_cap, ht.2.1⟩)
    have hmLeSz : S0.nDeg.getD t 0 ≤ S0.nSize.getD t 0 := by
      have h1 : (S0.torsoHGraph t).edges.card ≤ (S0.torsoHGraph t).size := by unfold HGraph.size; wr_omega
      rw [hcs.1, hTorsoEdges, ← hdegEq] at h1
      exact h1.trans (hszEq ▸ hcs.2)
    have hDecomp := connChipDecompCost_le_torso (s := s) (kB := k - 1) (r := 2 * k)
      (by wr_omega) (by wr_omega) hmLeSz
    have hkEq : k - 1 + 1 = k := by wr_omega
    rw [hkEq] at hDecomp
    have hCapV := connChipDecompCapV_le_torso hk1 hks hmLeSz
    have hP6 : s ^ (6 * k) ≤ s ^ (66 * k) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have hP1 : 1 ≤ s ^ (66 * k) := Nat.one_le_pow _ _ (by wr_omega)
    have hkPow : k ≤ s ^ (66 * k) := hks.trans (Nat.le_self_pow (by wr_omega) s)
    have hCapV' : 50 * connChipDecompCapV s (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) ≤
        2500 * s ^ (66 * k) * (S0.nSize.getD t 0 + 1) := by
      calc 50 * connChipDecompCapV s (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0)
          ≤ 50 * (50 * s ^ (6 * k) * (S0.nSize.getD t 0 + 1)) := Nat.mul_le_mul_left 50 hCapV
        _ = 2500 * s ^ (6 * k) * (S0.nSize.getD t 0 + 1) := by ring
        _ ≤ 2500 * s ^ (66 * k) * (S0.nSize.getD t 0 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2500 hP6)
    have hLin : 10000 * ((2 * k + 1) * S0.nDeg.getD t 0 + 2 * k + S0.nSize.getD t 0 + 1) + 50 ≤
        50000 * s ^ (66 * k) * (S0.nSize.getD t 0 + 1) := by
      have hkm : (2 * k + 1) * S0.nDeg.getD t 0 ≤ (3 * s ^ (66 * k)) * S0.nSize.getD t 0 :=
        Nat.mul_le_mul (by wr_omega) hmLeSz
      wr_nlinarith only [hkm, hkPow, hP1]
    wr_nlinarith only [hDecomp, hCapV', hLin]
  -- Sum `(S0.nSize.getD t 0 + 1)` over `Iset` using `SuperbranchDecomp.sum_torso_size_le`.
  have hSumSize : ∑ t ∈ Iset, (S0.nSize.getD t 0 + 1) ≤ 10 * k * (G.size + 1) := by
    let embed : (t : ℕ) → t ∈ Iset → S0.ActiveNode := fun t ht =>
      ⟨t, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) hV0.nodeNext_le,
       (Finset.mem_filter.mp ht).2.1⟩
    have hsub : Iset.attach.image (fun t => embed t.1 t.2) ⊆ hV0.toSBD.internals := by
      intro y hy
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert hV0.deg_ge2_of_isLeaf_zero (embed t ht) (Finset.mem_filter.mp ht).2.2 using 1
      exact hdeg_inst (embed t ht) _ _
    have hle := Finset.sum_le_sum_of_subset
      (f := fun x : S0.ActiveNode => (hV0.toSBD.torso x).size + 1) hsub
    have heq_img : ∑ y ∈ Iset.attach.image (fun t => embed t.1 t.2), ((hV0.toSBD.torso y).size + 1) =
        ∑ t ∈ Iset, (S0.nSize.getD t 0 + 1) := by
      rw [Finset.sum_image (fun ⟨a, _⟩ _ ⟨b, _⟩ _ h => Subtype.ext (congrArg (fun z : S0.ActiveNode => z.1) h))]
      rw [← Finset.sum_attach Iset (fun t => S0.nSize.getD t 0 + 1)]
      refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ => ?_
      congr 1
      have hdeg := hV0.deg_ge2_of_isLeaf_zero (embed t ht) (Finset.mem_filter.mp ht).2.2
      exact (SBDState.nSize_eq_torso_size hV0 hVA0.2 hdeg).symm
    have hTorsoSum : ∑ x ∈ hV0.toSBD.internals, (hV0.toSBD.torso x).size ≤
        3 * (hV0.toSBD.adhSize + 1) * G.edges.card := hV0.toSBD.sum_torso_size_le
    have hCardInt : hV0.toSBD.internals.card ≤ G.edges.card := by
      have hd := hV0.toSBD.sum_degree_internals_le
      have h3 : 3 * hV0.toSBD.internals.card ≤ ∑ x ∈ hV0.toSBD.internals, hV0.toSBD.tree.degree x := by
        calc 3 * hV0.toSBD.internals.card = ∑ _x ∈ hV0.toSBD.internals, 3 := by simp [Nat.mul_comm]
          _ ≤ ∑ x ∈ hV0.toSBD.internals, hV0.toSBD.tree.degree x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx2 : 2 ≤ hV0.toSBD.tree.degree x := (Finset.mem_filter.mp hx).2
            rcases hV0.supercubic x with hle1 | hge3
            · exfalso
              have hle1' : hV0.toSBD.tree.degree x ≤ 1 := by convert hle1 using 1; exact hdeg_inst x _ _
              wr_omega
            · convert hge3 using 1; exact hdeg_inst x _ _
      wr_omega
    have hEdgesLe : G.edges.card ≤ G.size := by unfold HGraph.size; wr_omega
    calc ∑ t ∈ Iset, (S0.nSize.getD t 0 + 1)
        ≤ ∑ x ∈ hV0.toSBD.internals, ((hV0.toSBD.torso x).size + 1) := heq_img ▸ hle
      _ = (∑ x ∈ hV0.toSBD.internals, (hV0.toSBD.torso x).size) + hV0.toSBD.internals.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 * (2 * k + 1) * G.edges.card + G.edges.card := by
          have := Nat.mul_le_mul_right G.edges.card (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hAdh0 1))
          wr_omega
      _ ≤ 10 * k * (G.size + 1) := by wr_nlinarith only [hk1, hEdgesLe]
  -- Combine `collectRemWork` and `mainRefineWorkBound`.
  have hColEq : collectRemWork S0 s k 0 =
      (∑ t ∈ Iset, connChipDecompCost s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0)) +
      100 * S0.nodeNext := by
    unfold collectRemWork collectItemWork
    rw [Nat.Ico_zero_eq_range]
    have h1 : (∑ t ∈ Finset.range S0.nodeNext,
        if S0.nActive.getD t 0 = 1 ∧ S0.nIsLeaf.getD t 0 = 0 then
          connChipDecompCost s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) + 100
        else 100) =
        (∑ t ∈ Finset.range S0.nodeNext,
          if mainIntMask S0 t then
            connChipDecompCost s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0)
          else 0) +
        ∑ _t ∈ Finset.range S0.nodeNext, 100 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by
        by_cases h : S0.nActive.getD t 0 = 1 ∧ S0.nIsLeaf.getD t 0 = 0 <;>
          simp only [mainIntMask, h, and_self, ↓reduceIte, zero_add]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_comm S0.nodeNext 100]
  have hRefEq : mainRefineWorkBound S0 s k =
      ∑ t ∈ Iset,
        (50 * connChipDecompCapV s (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) +
         10000 * ((2 * k + 1) * S0.nDeg.getD t 0 + 2 * k + S0.nSize.getD t 0 + 1) + 50) := by
    unfold mainRefineWorkBound; rw [← Finset.sum_filter]
  have hTotSum : (∑ t ∈ Iset, connChipDecompCost s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0)) +
      mainRefineWorkBound S0 s k ≤ 2000000000000 * s ^ (67 * k) * (G.size + 1) := by
    rw [hRefEq, ← Finset.sum_add_distrib]
    have hkLe : k ≤ s ^ k := hks.trans (Nat.le_self_pow (by wr_omega) s)
    calc _ ≤ ∑ t ∈ Iset, 100001000000 * s ^ (66 * k) * (S0.nSize.getD t 0 + 1) :=
          Finset.sum_le_sum hItemLe
      _ = 100001000000 * s ^ (66 * k) * ∑ t ∈ Iset, (S0.nSize.getD t 0 + 1) := (Finset.mul_sum ..).symm
      _ ≤ 100001000000 * s ^ (66 * k) * (10 * k * (G.size + 1)) := Nat.mul_le_mul_left _ hSumSize
      _ = 1000010000000 * (s ^ (66 * k) * k) * (G.size + 1) := by ring
      _ ≤ 1000010000000 * (s ^ (66 * k) * s ^ k) * (G.size + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkLe))
      _ = 1000010000000 * s ^ (66 * k + k) * (G.size + 1) := by rw [← pow_add]
      _ ≤ 2000000000000 * s ^ (67 * k) * (G.size + 1) := by
          have : 66 * k + k = 67 * k := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  unfold tangleUnbrMainCost
  rw [hColEq]
  wr_omega

end MinorDecomp
