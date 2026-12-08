module

public import MinorDecomp.Dyn.WramBKProject
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Trunk Projection Assembly (`bkProject` and `bkProjectMod`, `[Dyn2023, Lemma A.3]`)

This file completes the deterministic `WordRAM` implementation of `projectCharModel`
(`MinorDecomp/Dyn/WramBK.lean`), building on the trunk-marking procedures in
`MinorDecomp/Dyn/WramBKProject.lean`:

* **Section 1:** Exact bridges connecting the flat trunk-marking arrays (`projTermList`,
  `projRootLoop`, `projTrunkList`, `bufTrunkDeg`, `projCritList`, `projHeadList`,
  `projOrderedHeads`) to `stateTrunkData` (`MinorDecomp/Dyn/BKTrunk.lean`) and
  `projectCharModel`.
* **Section 2:** Verified segment-walking and node-building procedures (`bkProjSegHead`,
  `bkProjNextInSeg`, `bkProjWriteAlpha`, `bkProjNodeDelta`, `bkProjAppendShifted`,
  `bkProjBuildRaw`, `bkProjWriteNode`).
* **Section 3:** Full projection procedure `bkProject` computing
  `encodeBKState tw W (projectCharModel tw W (addCost ≠ 0) q B X' hX'_sub hq)` into `pout`,
  and composed deterministic module `bkProjectMod` (`bkProjectMod_noRand`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

namespace MinorDecomp.Dyn

/-! ## Section 1: Exact Bridges from Buffer Arrays to `stateTrunkData` -/

section BKProjBridges

variable {tw W : ℕ}

/-- Convenience extraction of the rooted tree components from `q.IsValid B.card` when `X' ⊆ B` is
nonempty. -/
lemma stateTrunkData_tree_eq (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card) :
    let L := stateTrunkData q hX'_sub hne hq
    (0 < q.1.1) ∧ (L.T.parent = q.2.parent) ∧ (L.T.root.1 = 0) := by
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
  have hq2 := hq.2; simp only [hB_ne, ↓reduceDIte] at hq2
  refine ⟨hq2.choose, rfl, rfl⟩

lemma stateTrunkData_bufParBounds (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card) :
    BufParBounds (encodeBKState tw W q) (bkNodeWords tw W) q.1.1 := by
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
  have hq2 := hq.2; simp only [hB_ne, ↓reduceDIte] at hq2
  obtain ⟨hm_pos, hroot, _, _, _⟩ := hq2
  have hlen := encodeBKState_length tw W q
  refine ⟨hm_pos, ?_, fun i hi1 him => ?_⟩
  · have h00 := encodeBKState_getElem_par tw W q hm_pos
    simp only [Nat.zero_mul, Nat.add_zero] at h00
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := 0) (by have := q.1.2; wr_omega); unfold bkNodeWords at this; wr_omega),
      h00, hroot.1]
  · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
      encodeBKState_getElem_par tw W q him]
    cases hp : q.2.parent ⟨i, him⟩ with
    | none =>
      exfalso
      have := hroot.eq_zero_of_parent_none ⟨i, him⟩ hp
      have h0i : i = 0 := congrArg Fin.val this; wr_omega
    | some p => simp only; have := p.2; wr_omega

lemma stateTrunkData_bufIsRooted (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card) :
    BufIsRooted (encodeBKState tw W q) tw W := by
  have htail : BufZeroTail (encodeBKState tw W q) tw W := by
    refine ⟨encodeBKState_length tw W q, fun i hiM him r hr => ?_⟩
    have h0 : (encodeBKState tw W q).getD 0 0 = q.1.1 := by
      rw [List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; unfold bkStateWords; wr_omega)]
      exact encodeBKState_getElem_zero tw W q
    rw [h0] at him
    have hlen := encodeBKState_length tw W q
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega)]
    simp only [encodeBKState]
    rw [List.getElem_append_right (by simp; wr_omega)]
    have hsub : 1 + i * bkNodeWords tw W + r - [q.1.1].length = i * bkNodeWords tw W + r := by simp; wr_omega
    simp only [hsub]
    have hf : ∀ j : ℕ, (if hj : j < q.1.1 then
        encodeBKNode tw W ((q.2.parent ⟨j, hj⟩).map Fin.val) (q.2.alpha ⟨j, hj⟩) (q.2.seq ⟨j, hj⟩).1
      else zeroBKNode tw W).length = bkNodeWords tw W := fun j => by
      split_ifs
      · exact encodeBKNode_length _ _ _ _ _
      · simp [zeroBKNode]
    have hget : ∀ (n a b : ℕ) (ha : a < n) (hb : b < bkNodeWords tw W),
        ((List.range n).flatMap fun j => if hj : j < q.1.1 then
          encodeBKNode tw W ((q.2.parent ⟨j, hj⟩).map Fin.val) (q.2.alpha ⟨j, hj⟩) (q.2.seq ⟨j, hj⟩).1
        else zeroBKNode tw W)[a * bkNodeWords tw W + b]'(by
          have hl : ((List.range n).flatMap fun j => if hj : j < q.1.1 then
              encodeBKNode tw W ((q.2.parent ⟨j, hj⟩).map Fin.val) (q.2.alpha ⟨j, hj⟩) (q.2.seq ⟨j, hj⟩).1
            else zeroBKNode tw W).length = n * bkNodeWords tw W := by
            clear ha hb
            induction n with
            | zero => simp
            | succ n' ih =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, ih, hf n']; ring
          rw [hl]; have : (a + 1) * bkNodeWords tw W ≤ n * bkNodeWords tw W := Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
        (if hj : a < q.1.1 then
          encodeBKNode tw W ((q.2.parent ⟨a, hj⟩).map Fin.val) (q.2.alpha ⟨a, hj⟩) (q.2.seq ⟨a, hj⟩).1
        else zeroBKNode tw W)[b]'(by rw [hf]; exact hb) := by
      intro n; induction n with
      | zero => intro _ _ ha; wr_omega
      | succ n' ih =>
        intro a b ha hb
        have hlp : ((List.range n').flatMap fun j => if hj : j < q.1.1 then
            encodeBKNode tw W ((q.2.parent ⟨j, hj⟩).map Fin.val) (q.2.alpha ⟨j, hj⟩) (q.2.seq ⟨j, hj⟩).1
          else zeroBKNode tw W).length = n' * bkNodeWords tw W := by
          clear ih ha hb
          induction n' with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append, ihk, hf k]; ring
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hlt : a < n'
        · rw [List.getElem_append_left (by rw [hlp]; have : (a + 1) * bkNodeWords tw W ≤ n' * bkNodeWords tw W := Nat.mul_le_mul_right _ (by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; wr_omega)]
          exact ih a b hlt hb
        · have heq : a = n' := by wr_omega
          subst heq
          rw [List.getElem_append_right (by rw [hlp]; wr_omega)]
          simp only [hlp, Nat.add_sub_cancel_left]
    have := hget (bkMaxNodes W) i r hiM hr
    simp only [show ¬ i < q.1.1 by wr_omega, ↓reduceDIte, zeroBKNode, List.getElem_replicate] at this
    exact this
  have hv := (bufValid_iff_exists_encodeBKState htail).mpr ⟨q, rfl, hq⟩
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
  have h2 := hv.2; simp only [hB_ne, ↓reduceIte] at h2
  exact h2.1

/-- Complete correspondence between the flat trunk-marking arrays and `L := stateTrunkData q ...`. -/
theorem projArrays_bridge (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card) :
    let buf := encodeBKState tw W q
    let sub := subIndicator W B X'
    let m := q.1.1
    let L := stateTrunkData q hX'_sub hne hq
    let anc := (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
    let term := projTermList buf sub tw W m
    let r := (projRootLoop anc term m m).1
    let trunk := projTrunkList anc term m r m
    let crit := projCritList buf term trunk tw W m
    let head := projHeadList buf sub trunk crit tw W m
    (∀ x ∈ anc, x ≤ 1) ∧
    (∀ u : Fin m, term.getD u.1 0 = if u ∈ L.termSet then 1 else 0) ∧
    (r = L.trunkRoot.1) ∧
    (∀ u : Fin m, trunk.getD u.1 0 = if u ∈ L.trunkNodes then 1 else 0) ∧
    (∀ u : Fin m, crit.getD u.1 0 = if u ∈ L.critNodes then 1 else 0) ∧
    (∀ u : Fin m, head.getD u.1 0 = if u ∈ L.segHeads then 1 else 0) ∧
    (projOrderedHeads head r m = (orderedSegHeads L).map Fin.val) := by
  intro buf sub m L anc term r trunk crit head
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
  have hq2 := hq.2; simp only [hB_ne, ↓reduceDIte] at hq2
  have hm_pos : 0 < m := hq2.choose
  have hroot : IsRootedParent hm_pos q.2.parent := hq2.choose_spec.choose
  have hlen := encodeBKState_length tw W q
  have h0 : buf.getD 0 0 = m := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q
  have hanc_len : anc.length = m * m := by rw [ancMatLoop_length, List.length_replicate]
  have hanc_get : ∀ a u : Fin m, anc.getD (a.1 * m + u.1) 0 = if L.T.Ancestor a u then 1 else 0 :=
    fun a u => ancMatLoop_encodeBKState_getD q hm_pos hroot a u
  have hanc01 : ∀ x ∈ anc, x ≤ 1 := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    rw [hanc_len] at hidx
    let a := idx / m
    let u := idx % m
    have ha : a < m := Nat.div_lt_of_lt_mul (by wr_omega)
    have hu : u < m := Nat.mod_lt _ hm_pos
    have hidx_eq : idx = a * m + u := by
      have := Nat.div_add_mod idx m; dsimp only [a, u]; rw [Nat.mul_comm]; wr_omega
    have hg := hanc_get ⟨a, ha⟩ ⟨u, hu⟩
    rw [← hidx_eq, List.getD_eq_getElem _ _ (by wr_omega)] at hg
    rw [hg]; split_ifs <;> wr_omega
  have hterm : ∀ u : Fin m, term.getD u.1 0 = if u ∈ L.termSet then 1 else 0 := by
    intro u
    rw [List.getD_eq_getElem _ _ (by simp [term, projTermList])]
    simp only [term, projTermList, List.getElem_map, List.getElem_range]
    have hiff := mem_termSet_iff_bufIsTop q hX'_sub hne hq u
    unfold BufProjIsTerm
    by_cases hm : u ∈ L.termSet
    · rw [ite_eq_left (hiff.mp hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hiff.mpr hm), ite_eq_right hm]
  have hca_iff : ∀ u : Fin m, BufIsCommonAnc anc term m u.1 ↔ ∀ t ∈ L.termSet, L.T.Ancestor u t := by
    intro u
    unfold BufIsCommonAnc
    constructor
    · intro hca t ht
      have h1 := hca t.1 t.2 (by rw [hterm t, ite_eq_left ht])
      rw [hanc_get u t] at h1
      by_contra hno; rw [ite_eq_right hno] at h1; wr_omega
    · intro hca t ht ht1
      have htm : ⟨t, ht⟩ ∈ L.termSet := by
        rw [hterm ⟨t, ht⟩] at ht1; by_contra hno; rw [ite_eq_right hno] at ht1; wr_omega
      rw [hanc_get u ⟨t, ht⟩, ite_eq_left (hca ⟨t, ht⟩ htm)]
  have hcnt_eq : ∀ u : Fin m, bufAncCount anc m u.1 m = L.T.depth u + 1 := by
    intro u
    rw [← ancCount_eq_depth_succ L.T u]
    unfold bufAncCount
    congr 1
    apply List.ext_getElem (by simp [m])
    intro a ha1 _
    have ha : a < m := by simp at ha1; exact ha1
    simp only [List.getElem_map, List.getElem_range]
    have hq_ha : a < q.1.1 := ha
    rw [dif_pos hq_ha]
    exact hanc_get ⟨a, ha⟩ u
  have hr_eq : r = L.trunkRoot.1 := by
    refine projRootLoop_eq_unique_max L.trunkRoot.2
      ((hca_iff L.trunkRoot).mpr fun t ht => L.trunkRoot_ancestor_term ht)
      (by rw [hcnt_eq L.trunkRoot]; wr_omega)
      (fun u hu hca hne_r => ?_)
    rw [hcnt_eq ⟨u, hu⟩, hcnt_eq L.trunkRoot]
    have hlt := trunkRoot_unique_max_depth L ⟨u, hu⟩ ((hca_iff ⟨u, hu⟩).mp hca) (fun heq => hne_r (congrArg Fin.val heq))
    wr_omega
  have htrunk : ∀ u : Fin m, trunk.getD u.1 0 = if u ∈ L.trunkNodes then 1 else 0 := by
    intro u
    rw [List.getD_eq_getElem _ _ (by simp [trunk, projTrunkList])]
    simp only [trunk, projTrunkList, List.getElem_map, List.getElem_range]
    have hiff : BufIsTrunk anc term m r u.1 ↔ u ∈ L.trunkNodes := by
      unfold BufIsTrunk
      rw [hr_eq, hanc_get L.trunkRoot u, L.mem_trunkNodes_iff]
      constructor
      · rintro ⟨h1, t, ht, ht1, haut⟩
        have hra : L.T.Ancestor L.trunkRoot u := by by_contra hno; rw [ite_eq_right hno] at h1; wr_omega
        have htm : ⟨t, ht⟩ ∈ L.termSet := by
          rw [hterm ⟨t, ht⟩] at ht1; by_contra hno; rw [ite_eq_right hno] at ht1; wr_omega
        have hau : L.T.Ancestor u ⟨t, ht⟩ := by
          rw [hanc_get u ⟨t, ht⟩] at haut; by_contra hno; rw [ite_eq_right hno] at haut; wr_omega
        exact ⟨hra, ⟨t, ht⟩, htm, hau⟩
      · rintro ⟨hra, t, htm, hau⟩
        exact ⟨ite_eq_left hra, t.1, t.2, by rw [hterm t, ite_eq_left htm], by rw [hanc_get u t, ite_eq_left hau]⟩
    by_cases hm : u ∈ L.trunkNodes
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
  have hdeg_eq : ∀ u : Fin m, bufTrunkDeg buf trunk tw W u.1 m = (L.trunkChildren u).card := by
    intro u
    unfold bufTrunkDeg
    have hsum_fin : ((List.range m).map fun c =>
        if trunk.getD c 0 = 1 ∧ buf.getD (1 + c * bkNodeWords tw W) 0 = u.1 + 1 then 1 else 0).sum =
        ∑ c : Fin m, if c ∈ L.trunkChildren u then 1 else 0 := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro c hc1 _
      have hc : c < m := by simp at hc1; exact hc1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk]
      have hpar_c : buf.getD (1 + c * bkNodeWords tw W) 0 =
          match q.2.parent ⟨c, hc⟩ with | none => 0 | some p => p.1 + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := c) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_par tw W q hc
      have hiff : (trunk.getD c 0 = 1 ∧ buf.getD (1 + c * bkNodeWords tw W) 0 = u.1 + 1) ↔
          ⟨c, hc⟩ ∈ L.trunkChildren u := by
        rw [htrunk ⟨c, hc⟩, hpar_c, L.mem_trunkChildren_iff]
        change (if ⟨c, hc⟩ ∈ L.trunkNodes then 1 else 0) = 1 ∧ _ ↔ q.2.parent ⟨c, hc⟩ = some u ∧ ⟨c, hc⟩ ∈ L.trunkNodes
        constructor
        · rintro ⟨ht1, hp1⟩
          have hcK : ⟨c, hc⟩ ∈ L.trunkNodes := by by_contra hno; rw [ite_eq_right hno] at ht1; wr_omega
          refine ⟨?_, hcK⟩
          cases hpc : q.2.parent ⟨c, hc⟩ with
          | none => rw [hpc] at hp1; change 0 = u.1 + 1 at hp1; wr_omega
          | some p =>
            rw [hpc] at hp1; change p.1 + 1 = u.1 + 1 at hp1
            exact congrArg some (Fin.ext (by wr_omega))
        · rintro ⟨hpc, hcK⟩
          rw [hpc, ite_eq_left hcK]; exact ⟨rfl, rfl⟩
      by_cases hm : (⟨c, hc⟩ : Fin m) ∈ L.trunkChildren u
      · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
      · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
    rw [hsum_fin, Finset.sum_boole, Nat.cast_id]
    have : Finset.univ.filter (fun c : Fin m => c ∈ L.trunkChildren u) = L.trunkChildren u := by ext c; simp
    rw [this]
  have hcrit : ∀ u : Fin m, crit.getD u.1 0 = if u ∈ L.critNodes then 1 else 0 := by
    intro u
    rw [List.getD_eq_getElem _ _ (by simp [crit, projCritList])]
    simp only [crit, projCritList, List.getElem_map, List.getElem_range]
    have hiff : BufIsCrit buf term trunk tw W u.1 ↔ u ∈ L.critNodes := by
      unfold BufIsCrit
      rw [h0, htrunk u, hterm u, hdeg_eq u]
      simp only [LabeledTrunkData.critNodes, Finset.mem_filter]
      by_cases huK : u ∈ L.trunkNodes <;> by_cases hut : u ∈ L.termSet <;> simp [huK, hut]
    by_cases hm : u ∈ L.critNodes
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
  have hhead : ∀ u : Fin m, head.getD u.1 0 = if u ∈ L.segHeads then 1 else 0 := by
    intro u
    rw [List.getD_eq_getElem _ _ (by simp [head, projHeadList])]
    simp only [head, projHeadList, List.getElem_map, List.getElem_range]
    have hiff : BufIsHead buf sub trunk crit tw W u.1 ↔ u ∈ L.segHeads := by
      unfold BufIsHead; dsimp only
      rw [htrunk u, hcrit u, L.mem_segHeads_iff, LabeledTrunkData.IsSegHead]
      have hpar_u : buf.getD (1 + u.1 * bkNodeWords tw W) 0 =
          match q.2.parent u with | none => 0 | some p => p.1 + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_par tw W q u.2
      rw [hpar_u]
      cases hpu : q.2.parent u with
      | none =>
        change ((if u ∈ L.trunkNodes then 1 else 0) = 1 ∧
          ((if u ∈ L.critNodes then 1 else 0) = 1 ∨ (0 ≠ 0 ∧ _))) ↔
          (u ∈ L.trunkNodes ∧ (u ∈ L.critNodes ∨ (∃ p, q.2.parent u = some p ∧ _) ∨ (∃ p, q.2.parent u = some p ∧ _)))
        rw [hpu]
        by_cases huK : u ∈ L.trunkNodes <;> by_cases huc : u ∈ L.critNodes <;> simp [huK, huc]
      | some p =>
        change ((if u ∈ L.trunkNodes then 1 else 0) = 1 ∧
          ((if u ∈ L.critNodes then 1 else 0) = 1 ∨
            (p.1 + 1 ≠ 0 ∧ (crit.getD (p.1 + 1 - 1) 0 = 1 ∨ ¬ BufAlphaSubEq buf sub tw W (p.1 + 1 - 1) u.1)))) ↔
          (u ∈ L.trunkNodes ∧ (u ∈ L.critNodes ∨
            (∃ p', q.2.parent u = some p' ∧ p' ∈ L.critNodes) ∨
            (∃ p', q.2.parent u = some p' ∧ L.α p' ≠ L.α u)))
        simp only [Nat.add_sub_cancel, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, true_and, hcrit p, hpu, Option.some.injEq, exists_eq_left']
        have halpha_iff := alpha_eq_iff_sub_eq q hX'_sub hne hq p u
        have hnot_alpha : ¬ BufAlphaSubEq buf sub tw W p.1 u.1 ↔ L.α p ≠ L.α u := not_congr halpha_iff.symm
        by_cases huK : u ∈ L.trunkNodes <;> by_cases huc : u ∈ L.critNodes <;>
          by_cases hpc : p ∈ L.critNodes <;> simp [huK, huc, hpc, hnot_alpha]
    by_cases hm : u ∈ L.segHeads
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
  have hord : projOrderedHeads head r m = (orderedSegHeads L).map Fin.val := by
    unfold projOrderedHeads orderedSegHeads
    rw [hr_eq, List.map_cons]
    congr 1
    have hrange : List.range m = (List.finRange m).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i hi1 _; simp
    rw [hrange, List.filter_map]
    congr 1
    apply List.filter_congr
    intro u _
    simp only [Function.comp_apply, hhead u]
    have hval_iff : (u.1 = L.trunkRoot.1) ↔ (u = L.trunkRoot) := Fin.ext_iff.symm
    by_cases hus : u ∈ L.segHeads <;> by_cases hur : u = L.trunkRoot <;> simp [hus, hur, hval_iff]
  exact ⟨hanc01, hterm, hr_eq, htrunk, hcrit, hhead, hord⟩

end BKProjBridges

/-! ## Section 2: Segment-Walking, Alpha/Delta, Raw Sequence, and Node-Writing Procedures -/

section WramBKProjNode

/-- Pure fuel-bounded parent climb stopping at the first node with `head[cur] = 1`. -/
def bufSegHeadAux (buf head : List ℕ) (tw W : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    if head.getD cur 0 = 1 then cur
    else bufSegHeadAux buf head tw W fuel (buf.getD (1 + cur * bkNodeWords tw W) 0 - 1)

/-- In `L = stateTrunkData q ...`, `bufSegHeadAux` starting from `u ∈ L.trunkNodes` with fuel
`L.T.depth u` reaches `(L.segHead u).1` in `L.T.depth u - L.T.depth (L.segHead u)` steps. -/
lemma bufSegHeadAux_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card)
    {head : List ℕ} (hhead : ∀ u : Fin q.1.1, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) :
    ∀ (d : ℕ) (u : Fin q.1.1), u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes →
      (stateTrunkData q hX'_sub hne hq).T.depth u ≤ d →
      bufSegHeadAux (encodeBKState tw W q) head tw W d u.1 =
        ((stateTrunkData q hX'_sub hne hq).segHead u).1 := by
  let L := stateTrunkData q hX'_sub hne hq
  have hlen := encodeBKState_length tw W q
  intro d
  induction d with
  | zero =>
    intro u huK hdep
    change L.T.depth u ≤ 0 at hdep
    have hur : u = L.trunkRoot := by
      have hanc := (L.mem_trunkNodes_iff.mp huK).1
      have h1 := L.T.depth_le_of_ancestor hanc
      exact (L.T.eq_of_ancestor_of_depth_eq hanc (by wr_omega)).symm
    rw [hur, L.segHead_of_isSegHead (L.mem_segHeads_iff.mp L.trunkRoot_mem_segHeads)]
    rfl
  | succ d ih =>
    intro u huK hdep
    change L.T.depth u ≤ d + 1 at hdep
    simp only [bufSegHeadAux, hhead u]
    by_cases hus : u ∈ L.segHeads
    · rw [ite_eq_left hus]; simp only [↓reduceIte]
      rw [L.segHead_of_isSegHead (L.mem_segHeads_iff.mp hus)]
    · rw [ite_eq_right hus]; simp only [zero_ne_one, ↓reduceIte]
      have hne_r : u ≠ L.trunkRoot := fun heq => hus (heq ▸ L.trunkRoot_mem_segHeads)
      have hpar_ne := L.parent_ne_none_of_mem_trunkNodes huK hne_r
      cases hpu : L.T.parent u with
      | none => exact absurd hpu hpar_ne
      | some p =>
        have hpK : p ∈ L.trunkNodes := L.parent_mem_trunkNodes huK hne_r hpu
        have hdp : L.T.depth p < L.T.depth u := by have := L.T.depth_eq_succ_of_parent hpu; wr_omega
        have hpar_buf : (encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W) 0 = p.1 + 1 := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
            encodeBKState_getElem_par tw W q u.2]
          change (match L.T.parent u with | none => 0 | some x => x.1 + 1) = p.1 + 1
          rw [hpu]
        rw [hpar_buf, Nat.add_sub_cancel, ih p hpK (by change L.T.depth p ≤ d; wr_omega)]
        exact congrArg Fin.val (L.segHead_eq_of_not_isSegHead huK (fun hs => hus (L.mem_segHeads_iff.mpr hs)) hpu).symm

/-- Predicate guaranteeing that climbing from `u` hits `head = 1` within `fuel` valid parent steps. -/
def ValidSegClimb (buf head : List ℕ) (tw W m : ℕ) : ℕ → ℕ → Prop
  | 0, cur => cur < m ∧ head.getD cur 0 = 1
  | fuel + 1, cur =>
    cur < m ∧ (head.getD cur 0 = 1 ∨
      (1 ≤ buf.getD (1 + cur * bkNodeWords tw W) 0 ∧
       ValidSegClimb buf head tw W m fuel (buf.getD (1 + cur * bkNodeWords tw W) 0 - 1)))

lemma validSegClimb_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card)
    {head : List ℕ} (hhead : ∀ u : Fin q.1.1, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) :
    ∀ (d : ℕ) (u : Fin q.1.1), u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes →
      (stateTrunkData q hX'_sub hne hq).T.depth u ≤ d →
      ValidSegClimb (encodeBKState tw W q) head tw W q.1.1 d u.1 := by
  let L := stateTrunkData q hX'_sub hne hq
  have hlen := encodeBKState_length tw W q
  intro d
  induction d with
  | zero =>
    intro u huK hdep
    change L.T.depth u ≤ 0 at hdep
    have hur : u = L.trunkRoot := by
      have hanc := (L.mem_trunkNodes_iff.mp huK).1
      have h1 := L.T.depth_le_of_ancestor hanc
      exact (L.T.eq_of_ancestor_of_depth_eq hanc (by wr_omega)).symm
    exact ⟨u.2, by rw [hhead u, hur, ite_eq_left L.trunkRoot_mem_segHeads]⟩
  | succ d ih =>
    intro u huK hdep
    change L.T.depth u ≤ d + 1 at hdep
    refine ⟨u.2, ?_⟩
    by_cases hus : u ∈ L.segHeads
    · exact Or.inl (by rw [hhead u, ite_eq_left hus])
    · right
      have hne_r : u ≠ L.trunkRoot := fun heq => hus (heq ▸ L.trunkRoot_mem_segHeads)
      cases hpu : L.T.parent u with
      | none => exact absurd hpu (L.parent_ne_none_of_mem_trunkNodes huK hne_r)
      | some p =>
        have hpK := L.parent_mem_trunkNodes huK hne_r hpu
        have hdp : L.T.depth p < L.T.depth u := by have := L.T.depth_eq_succ_of_parent hpu; wr_omega
        have hpar_buf : (encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W) 0 = p.1 + 1 := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
            encodeBKState_getElem_par tw W q u.2]
          change (match L.T.parent u with | none => 0 | some x => x.1 + 1) = p.1 + 1
          rw [hpu]
        rw [hpar_buf, Nat.add_sub_cancel]
        exact ⟨by wr_omega, ih p hpK (by change L.T.depth p ≤ d; wr_omega)⟩

/-- Climbs parent pointers from `u` until `head[cur] == 1` and returns `cur`. -/
wram_def bkProjSegHead (pq, tw, W, phead, u) {
  cur := u
  stride := W + 2 * tw + 6
  while mem[phead + cur] == 0 {
    cur := mem[pq + 1 + cur * stride] - 1
  }
  return cur
}

def bkProjSegHeadSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, head, tw, W, fuel, u) args =>
    ⨆ (pq : ℕ) (phead : ℕ),
      ⌜args = [pq, tw, W, phead, u] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ head.length = buf.getD 0 0 ∧
        (∀ x ∈ head, x ≤ 1) ∧ ValidSegClimb buf head tw W (buf.getD 0 0) fuel u ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list phead head
  post := fun (buf, head, tw, W, fuel, u) args r =>
    ⨆ (pq : ℕ) (phead : ℕ),
      ⌜args = [pq, tw, W, phead, u] ∧ r = bufSegHeadAux buf head tw W fuel u⌝ *
        Assn.list pq buf * Assn.list phead head

theorem bkProjSegHead_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjSegHead) :
    Meets ws prog f ((bkProjSegHeadSpec ws).withCost fun (_, _, _, _, fuel, _) _ =>
      36 * fuel + 45) := by
  sep_enter ⟨buf, head, tw, W, fuel, u⟩ with hlen hmM hhead_len hhead01 hclimb hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hu_lt : u < buf.getD 0 0 := by cases fuel <;> exact hclimb.1
  sep_step; sep_step; subst hstride
  sep_while (fun (st : ℕ × ℕ) =>
    ⟨[pq, tw, W, phead, u, st.2, W + 2 * tw + 6],
     st.1 ≤ fuel ∧ st.2 < buf.getD 0 0 ∧ ValidSegClimb buf head tw W (buf.getD 0 0) st.1 st.2 ∧
       bufSegHeadAux buf head tw W st.1 st.2 = bufSegHeadAux buf head tw W fuel u,
     36 * st.1 + 16,
     [Assn.list pq buf, Assn.list phead head]⟩) (fun st => st.1) from (fuel, u) with ⟨rem, cur⟩
  · -- `head[cur] = 0`: must have `rem = rem' + 1`!
    have hcur_head : head[cur]'(by wr_omega) = head.getD cur 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    cases rem with
    | zero =>
      exfalso; have := hinv_2.2; rw [← hcur_head] at this; wr_omega
    | succ rem' =>
      have hstep_ok : 1 ≤ buf.getD (1 + cur * bkNodeWords tw W) 0 ∧
          ValidSegClimb buf head tw W (buf.getD 0 0) rem' (buf.getD (1 + cur * bkNodeWords tw W) 0 - 1) := by
        rcases hinv_2.2 with h1 | h2
        · exfalso; rw [← hcur_head] at h1; wr_omega
        · exact h2
      have hend : 1 + cur * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
        rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
      have hp_idx : cur * (W + 2 * tw + 6) + 1 < buf.length := by unfold bkNodeWords at hend; wr_omega
      have hp_getD : buf[cur * (W + 2 * tw + 6) + 1]'hp_idx = buf.getD (1 + cur * bkNodeWords tw W) 0 := by
        rw [← List.getD_eq_getElem _ _ hp_idx]; congr 1; unfold bkNodeWords; wr_omega
      have haux_step : bufSegHeadAux buf head tw W rem' (buf[cur * (W + 2 * tw + 6) + 1]'hp_idx - 1) =
          bufSegHeadAux buf head tw W fuel u := by
        rw [hp_getD, ← hinv_3]
        simp only [bufSegHeadAux, ← hcur_head, hcond, zero_ne_one, ↓reduceIte]
      have hval_next : ValidSegClimb buf head tw W (buf.getD 0 0) rem'
          (buf[cur * (W + 2 * tw + 6) + 1]'hp_idx - 1) := by rw [hp_getD]; exact hstep_ok.2
      have hnext_lt : buf[cur * (W + 2 * tw + 6) + 1]'hp_idx - 1 < buf.getD 0 0 := by
        cases rem' <;> exact hval_next.1
      sep_step
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup_of_le (rem', buf[cur * (W + 2 * tw + 6) + 1]'hp_idx - 1) le_rfl) le_rfl)
      sep_entail
  · -- `head[cur] = 1`: exit!
    have hcur_head : head[cur]'(by wr_omega) = head.getD cur 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hh01 : head[cur]'(by wr_omega) ≤ 1 := hhead01 _ (List.getElem_mem (by wr_omega))
    have hh1 : head.getD cur 0 = 1 := by rw [← hcur_head]; wr_omega
    have hret : cur = bufSegHeadAux buf head tw W fuel u := by
      rw [← hinv_3]
      cases rem with
      | zero => rfl
      | succ r => simp only [bufSegHeadAux, hh1, ↓reduceIte]
    sep_run

/-- Unique non-segHead trunk child of `u` in `0 .. m - 1`, or `m` if none exists. -/
noncomputable def bufNextInSeg (buf trunk head : List ℕ) (tw W m u : ℕ) : ℕ :=
  if h : ∃ c < m, trunk.getD c 0 = 1 ∧ head.getD c 0 = 0 ∧ buf.getD (1 + c * bkNodeWords tw W) 0 = u + 1
  then Nat.find h else m

/-- Scans `c in 0 .. m` for a non-segHead trunk child of `u`, returning `c` or `m`. -/
wram_def bkProjNextInSeg (pq, tw, W, ptrunk, phead, u) {
  m := mem[pq]
  stride := W + 2 * tw + 6
  for c in 0 .. m {
    if mem[ptrunk + c] == 1 {
      if mem[phead + c] == 0 {
        if mem[pq + 1 + c * stride] == u + 1 {
          return c
        }
      }
    }
  }
  return m
}

noncomputable def bkProjNextInSegSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, trunk, head, tw, W, u) args =>
    ⨆ (pq : ℕ) (ptrunk : ℕ) (phead : ℕ),
      ⌜args = [pq, tw, W, ptrunk, phead, u] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ trunk.length = buf.getD 0 0 ∧ head.length = buf.getD 0 0 ∧
        u < buf.getD 0 0 ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list ptrunk trunk * Assn.list phead head
  post := fun (buf, trunk, head, tw, W, u) args r =>
    ⨆ (pq : ℕ) (ptrunk : ℕ) (phead : ℕ),
      ⌜args = [pq, tw, W, ptrunk, phead, u] ∧ r = bufNextInSeg buf trunk head tw W (buf.getD 0 0) u⌝ *
        Assn.list pq buf * Assn.list ptrunk trunk * Assn.list phead head

theorem bkProjNextInSeg_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjNextInSeg) :
    Meets ws prog f ((bkProjNextInSegSpec ws).withCost fun (buf, _, _, _, _, _) _ =>
      62 * buf.getD 0 0 + 45) := by
  sep_enter ⟨buf, trunk, head, tw, W, u⟩ with hlen hmM htr_len hhd_len hu hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  sep_step; sep_step; subst hstride
  sep_for (fun c =>
    ⟨[pq, tw, W, ptrunk, phead, u, buf[0]'hlen_pos, W + 2 * tw + 6, c],
     c ≤ buf.getD 0 0 ∧ ∀ j < c, ¬ (trunk.getD j 0 = 1 ∧ head.getD j 0 = 0 ∧
       buf.getD (1 + j * bkNodeWords tw W) 0 = u + 1),
     48 * (buf.getD 0 0 - c) + 8,
     [Assn.list pq buf, Assn.list ptrunk trunk, Assn.list phead head]⟩)
  · have hhi' : c < buf.getD 0 0 := hget0 ▸ hhi
    have hend : 1 + c * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
      rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
    have hc_idx : c * (W + 2 * tw + 6) + 1 < buf.length := by unfold bkNodeWords at hend; wr_omega
    have htr_getD : trunk[c]'(by wr_omega) = trunk.getD c 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hhd_getD : head[c]'(by wr_omega) = head.getD c 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpar_getD : buf[c * (W + 2 * tw + 6) + 1]'hc_idx = buf.getD (1 + c * bkNodeWords tw W) 0 := by
      rw [← List.getD_eq_getElem _ _ hc_idx]; congr 1; unfold bkNodeWords; wr_omega
    sep_step
    · sep_step
      · sep_step
        · have hex : ∃ j < buf.getD 0 0, trunk.getD j 0 = 1 ∧ head.getD j 0 = 0 ∧
              buf.getD (1 + j * bkNodeWords tw W) 0 = u + 1 :=
            ⟨c, hhi', by rw [← htr_getD]; exact hcond, by rw [← hhd_getD]; exact hcond_1,
              by rw [← hpar_getD]; exact hcond_2⟩
          have hfind : Nat.find hex = c := by
            have hle : Nat.find hex ≤ c := Nat.find_min' hex ⟨hhi', by rw [← htr_getD]; exact hcond,
              by rw [← hhd_getD]; exact hcond_1, by rw [← hpar_getD]; exact hcond_2⟩
            have hsp := Nat.find_spec hex
            by_contra hne
            exact hinv_1 (Nat.find hex) (by wr_omega) hsp.2
          have hres : c = bufNextInSeg buf trunk head tw W (buf.getD 0 0) u := by
            unfold bufNextInSeg; rw [dite_eq_left hex, hfind]
          sep_run
        · sep_run
          intro j hj hcontra
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hinv_1 j hlt hcontra
          · rw [← hpar_getD] at hcontra; exact hcond_2 hcontra.2.2
      · sep_run
        intro j hj hcontra
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_1 j hlt hcontra
        · rw [← hhd_getD] at hcontra; exact hcond_1 hcontra.2.1
    · sep_run
      intro j hj hcontra
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hinv_1 j hlt hcontra
      · rw [← htr_getD] at hcontra; exact hcond hcontra.1
  · have hno : ¬ ∃ c < buf.getD 0 0, trunk.getD c 0 = 1 ∧ head.getD c 0 = 0 ∧
        buf.getD (1 + c * bkNodeWords tw W) 0 = u + 1 := by
      rintro ⟨c, hc, h1, h2, h3⟩; exact hinv_1 c (hget0.symm ▸ hc) ⟨h1, h2, h3⟩
    have hres : buf[0]'hlen_pos = bufNextInSeg buf trunk head tw W (buf.getD 0 0) u := by
      unfold bufNextInSeg; rw [dite_eq_right hno, hget0]
    sep_run

/-- Writes the projected `alpha` vector of node `h` into `pnode + 1 .. pnode + W + 1`. -/
wram_def bkProjWriteAlpha (fillP : ℕ) (pq, tw, W, psub, h, pnode) {
  _r := fillP(pnode + 1, W + 1, 0)
  stride := W + 2 * tw + 6
  base := 1 + h * stride + 1
  rank := 0
  for k in 0 .. W + 1 {
    if mem[psub + k] == 1 {
      a := mem[pq + base + k]
      mem[pnode + 1 + rank] := a
      rank := rank + 1
    }
    skip
  }
  return 0
}

def bkProjWriteAlphaSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, tw, W, h) args =>
    ⨆ (pq : ℕ) (psub : ℕ) (pnode : ℕ),
      ⌜args = [pq, tw, W, psub, h, pnode] ∧ buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧
        (∀ k < W + 1, sub.getD k 0 ≤ 1) ∧ h < bkMaxNodes W ∧
        (∀ k < W + 1, buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 ≤ 1) ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.block (pnode + 1) (W + 1)
  post := fun (buf, sub, tw, W, h) args r =>
    ⨆ (pq : ℕ) (psub : ℕ) (pnode : ℕ),
      ⌜args = [pq, tw, W, psub, h, pnode] ∧ r = 0⌝ *
        Assn.list pq buf * Assn.list psub sub *
        Assn.list (pnode + 1) (projAlphaList buf sub tw W h (W + 1))

theorem bkProjWriteAlpha_meets {ws : ℕ} {prog : Program} {f fillP : ℕ} {Tfill : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjWriteAlpha fillP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length)) :
    Meets ws prog f ((bkProjWriteAlphaSpec ws).withCost fun (_, _, _, W, _) _ =>
      Tfill (W + 1) + 60 * (W + 1) + 55) := by
  sep_enter ⟨buf, sub, tw, W, h⟩ with hlen hsub_len hsub01 hhM ha01 hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + h * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [hlen]; exact bkNode_end_le_stateWords hhM
  have hbase_lt : 1 + h * (W + 2 * tw + 6) + 1 + (W + 1) ≤ buf.length := by unfold bkNodeWords at hend; wr_omega
  sep_apply (show Assn.block (pnode + 1) (W + 1) =
    ⨆ initA : List ℕ, ⌜initA.length = W + 1⌝ * Assn.list (pnode + 1) initA from rfl)
  sep_step
  have hrep_eq : List.replicate initA.length 0 = projAlphaList buf sub tw W h 0 := by
    rw [h_1, projAlphaList_zero]
  rw [hrep_eq]
  sep_step; subst hstride
  sep_step; subst hbase
  sep_step
  have hsum_le : ∀ t ≤ W + 1, (sub.take t).sum ≤ t := by
    intro t ht; induction t with
    | zero => simp
    | succ t' ih =>
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.sum_append, List.sum_singleton]
      have := hsub01 t' (by wr_omega); rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
      have := ih (by wr_omega); wr_omega
  sep_for (fun k (a0 : ℕ) =>
    ⟨[pq, tw, W, psub, h, pnode, 0, W + 2 * tw + 6, 1 + h * (W + 2 * tw + 6) + 1,
      (sub.take k).sum, k, a0],
     k ≤ W + 1,
     42 * (W + 1 - k) + 8,
     [Assn.list pq buf, Assn.list psub sub,
      Assn.list (pnode + 1) (projAlphaList buf sub tw W h k)]⟩) with a0
  · have hsub_getD : sub.getD k 0 = sub[k]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hsum_k : (sub.take k).sum ≤ k := hsum_le k (by wr_omega)
    have hsum_succ : (sub.take (k + 1)).sum = (sub.take k).sum + sub[k]'(by wr_omega) := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.sum_append, List.sum_singleton]
    have hplen : (projAlphaList buf sub tw W h k).length = W + 1 := projAlphaList_length _ _ _ _ _ _
    sep_step
    · -- `sub[k] = 1`
      have hk_idx : h * (W + 2 * tw + 6) + k + 2 < buf.length := by wr_omega
      have hs1 : sub.getD k 0 = 1 := hsub_getD.trans hcond
      sep_step -- seq_assoc
      sep_step -- a := mem[...]
      have ha_getD : a = buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 := by
        rw [ha, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
      have hset_eq : (projAlphaList buf sub tw W h k).set ((sub.take k).sum) a =
          projAlphaList buf sub tw W h (k + 1) := by
        rw [ha_getD]; exact projAlphaList_step_one hhi hsub_len hsub01 hs1 (ha01 k hhi)
      sep_step -- seq_assoc
      sep_step -- mem[pnode + 1 + rank] := a
      rw [hset_eq]
      sep_run
    · -- `sub[k] = 0`
      have hs0 : sub.getD k 0 = 0 := by have := hsub01 k hhi; wr_omega
      have hstep0 : projAlphaList buf sub tw W h (k + 1) = projAlphaList buf sub tw W h k :=
        projAlphaList_step_zero hs0
      rw [← hstep0]
      sep_run
  · sep_run
  · rw [h_1]; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-- Computes `projDeltaSum buf sub tw W addCost u (W + 1)`: number of boundary vertices in
`alpha[u]` dropped from `X'` when `addCost ≠ 0`, or `0` when `addCost = 0`. -/
wram_def bkProjNodeDelta (pq, tw, W, addCost, psub, u) {
  if addCost == 0 {
    return 0
  }
  stride := W + 2 * tw + 6
  base := 1 + u * stride + 1
  d := 0
  for k in 0 .. W + 1 {
    if mem[psub + k] == 0 {
      if mem[pq + base + k] == 1 {
        d := d + 1
      }
    }
  }
  return d
}

def bkProjNodeDeltaSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, tw, W, addCost, u) args =>
    ⨆ (pq : ℕ) (psub : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, u] ∧ buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧
        u < bkMaxNodes W ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub
  post := fun (buf, sub, tw, W, addCost, u) args r =>
    ⨆ (pq : ℕ) (psub : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, u] ∧ r = projDeltaSum buf sub tw W addCost u (W + 1)⌝ *
        Assn.list pq buf * Assn.list psub sub

theorem bkProjNodeDelta_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjNodeDelta) :
    Meets ws prog f ((bkProjNodeDeltaSpec ws).withCost fun (_, _, _, W, _, _) _ =>
      50 * (W + 1) + 45) := by
  sep_enter ⟨buf, sub, tw, W, addCost, u⟩ with hlen hsub_len huM hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + u * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [hlen]; exact bkNode_end_le_stateWords huM
  sep_step
  · have h0 : projDeltaSum buf sub tw W addCost u (W + 1) = 0 := by simp [projDeltaSum, hcond]
    sep_run
  · have hbase_lt : 1 + u * (W + 2 * tw + 6) + 1 < 2 ^ ws := by unfold bkNodeWords at hend; wr_omega
    sep_step -- skip
    sep_step; subst hstride
    sep_step; subst hbase
    sep_step
    sep_for (fun k =>
      ⟨[pq, tw, W, addCost, psub, u, W + 2 * tw + 6, 1 + u * (W + 2 * tw + 6) + 1,
        projDeltaSum buf sub tw W addCost u k, k],
       k ≤ W + 1,
       36 * (W + 1 - k) + 4,
       [Assn.list pq buf, Assn.list psub sub]⟩)
    · have hsub_getD : sub[k]'(by wr_omega) = sub.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hk_idx : u * (W + 2 * tw + 6) + k + 2 < buf.length := by unfold bkNodeWords at hend; wr_omega
      have ha_getD : buf[u * (W + 2 * tw + 6) + k + 2]'hk_idx = buf.getD (1 + u * bkNodeWords tw W + 1 + k) 0 := by
        rw [← List.getD_eq_getElem _ _ hk_idx]; congr 1; unfold bkNodeWords; wr_omega
      have hd_le := projDeltaSum_le buf sub tw W addCost u k
      have hsucc := projDeltaSum_succ buf sub tw W addCost u k
      sep_step
      · sep_step
        · have hn : projDeltaSum buf sub tw W addCost u (k + 1) = projDeltaSum buf sub tw W addCost u k + 1 := by
            rw [hsucc, ite_eq_left ⟨hcond, by rw [← hsub_getD]; exact hcond_1, by rw [← ha_getD]; exact hcond_2⟩]
          sep_run
        · have hn : projDeltaSum buf sub tw W addCost u (k + 1) = projDeltaSum buf sub tw W addCost u k := by
            rw [hsucc, ite_eq_right (fun h => by rw [← ha_getD] at h; exact hcond_2 h.2.2), Nat.add_zero]
          sep_run
      · have hn : projDeltaSum buf sub tw W addCost u (k + 1) = projDeltaSum buf sub tw W addCost u k := by
          rw [hsucc, ite_eq_right (fun h => by rw [← hsub_getD] at h; exact hcond_1 h.2.1), Nat.add_zero]
        sep_run
    · sep_run
    · simp [projDeltaSum]

/-- Appends `seq[cur].map (· + delta)` into `praw + rawLen`, returning `rawLen + seqLen[cur]`. -/
wram_def bkProjAppendShifted (pq, tw, W, cur, delta, praw, rawLen) {
  stride := W + 2 * tw + 6
  off := 1 + cur * stride + W + 2
  slen := mem[pq + off]
  for j in 0 .. slen {
    mem[praw + rawLen + j] := mem[pq + off + 1 + j] + delta
    skip
  }
  return rawLen + slen
}

def bkProjAppendShiftedSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, cur, delta, rawLen) args =>
    let slen := buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0
    ⨆ (pq : ℕ) (praw : ℕ),
      ⌜args = [pq, tw, W, cur, delta, praw, rawLen] ∧ buf.length = bkStateWords tw W ∧
        cur < bkMaxNodes W ∧ slen ≤ 2 * tw + 3 ∧
        (∀ j < slen, buf.getD (1 + cur * bkNodeWords tw W + W + 3 + j) 0 + delta < 2 ^ ws) ∧
        rawLen + slen + bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.block (praw + rawLen) slen
  post := fun (buf, tw, W, cur, delta, rawLen) args r =>
    let slen := buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0
    let s := (buf.drop (1 + cur * bkNodeWords tw W + W + 3)).take slen
    ⨆ (pq : ℕ) (praw : ℕ),
      ⌜args = [pq, tw, W, cur, delta, praw, rawLen] ∧ r = rawLen + slen⌝ *
        Assn.list pq buf * Assn.list (praw + rawLen) (s.map (· + delta))

theorem bkProjAppendShifted_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjAppendShifted) :
    Meets ws prog f ((bkProjAppendShiftedSpec ws).withCost fun (buf, tw, W, cur, _, _) _ =>
      40 * buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0 + 45) := by
  sep_enter ⟨buf, tw, W, cur, delta, rawLen⟩ with hlen hcurM hslen_le hsum_w hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + cur * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [hlen]; exact bkNode_end_le_stateWords hcurM
  have hoff_lt : 1 + cur * (W + 2 * tw + 6) + W + 2 < buf.length := by unfold bkNodeWords at hend; wr_omega
  sep_step; subst hstride
  sep_step; subst hoff
  sep_step
  have hslen_getD : slen = buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0 := by
    rw [hslen, ← List.getD_eq_getElem]; rfl
  let base := 1 + cur * (W + 2 * tw + 6) + W + 3
  sep_for (fun j =>
    ⟨[pq, tw, W, cur, delta, praw, rawLen, W + 2 * tw + 6, 1 + cur * (W + 2 * tw + 6) + W + 2, slen, j],
     j ≤ slen,
     26 * (slen - j) + 4,
     [Assn.list pq buf,
      Assn.list (praw + rawLen) (((buf.drop base).take j).map (· + delta)),
      Assn.block (praw + rawLen + j) (slen - j)]⟩)
  · have hj_idx : cur * (W + 2 * tw + 6) + W + j + 4 < buf.length := by unfold bkNodeWords at hend; wr_omega
    have hval_getD : buf[cur * (W + 2 * tw + 6) + W + j + 4]'hj_idx =
        buf.getD (1 + cur * bkNodeWords tw W + W + 3 + j) 0 := by
      rw [← List.getD_eq_getElem _ _ hj_idx]; congr 1; unfold bkNodeWords; wr_omega
    have hv_w : buf[cur * (W + 2 * tw + 6) + W + j + 4]'hj_idx + delta < 2 ^ ws := by
      rw [hval_getD]; exact hsum_w j (by rw [← hslen_getD]; exact hhi)
    sep_apply (show Assn.block (praw + rawLen + j) (slen - j) =
      ⨆ x : ℕ, ((praw + rawLen + j) ↦ x) * Assn.block (praw + rawLen + j + 1) (slen - (j + 1)) from by
        conv_lhs => rw [show slen - j = (slen - (j + 1)) + 1 by wr_omega, Assn.block_succ])
    sep_step -- store
    have happ : Assn.list (praw + rawLen) (((buf.drop base).take j).map (· + delta)) *
        ((praw + rawLen + j) ↦ (buf[cur * (W + 2 * tw + 6) + W + j + 4]'hj_idx + delta)) =
        Assn.list (praw + rawLen) (((buf.drop base).take (j + 1)).map (· + delta)) := by
      have hlen_j : (((buf.drop base).take j).map (· + delta)).length = j := by
        rw [List.length_map, List.length_take, List.length_drop]
        have : base + j ≤ buf.length := by dsimp only [base]; unfold bkNodeWords at hend; wr_omega
        exact Nat.min_eq_left (by wr_omega)
      rw [show praw + rawLen + j = praw + rawLen + (((buf.drop base).take j).map (· + delta)).length by rw [hlen_j],
        ← Assn.list_singleton, ← Assn.list_append]
      congr 1
      have hlt_d : j < (buf.drop base).length := by rw [List.length_drop]; dsimp only [base]; unfold bkNodeWords at hend; wr_omega
      have hbj : base + j < buf.length := by dsimp only [base]; unfold bkNodeWords at hend; wr_omega
      rw [List.take_succ_eq_append_getElem hlt_d, List.map_append, List.map_singleton, List.getElem_drop]
      have hbuf_eq : buf[cur * (W + 2 * tw + 6) + W + j + 4]'hj_idx = buf[base + j]'hbj := by
        rw [← List.getD_eq_getElem _ _ hj_idx, ← List.getD_eq_getElem _ _ hbj]
        exact congrArg (fun idx => buf.getD idx 0) (by dsimp only [base]; wr_omega)
      rw [hbuf_eq]
    sep_apply happ
    sep_run
  · simp only [Nat.sub_self, Assn.block_zero]
    rw [hslen_getD]
    sep_run
  · simp only [List.take_zero, List.map_nil, Assn.list_nil, Nat.add_zero, Nat.sub_zero, one_mul, hslen_getD]
    refine Assn.credits_le_gc ?_; push_cast; wr_linarith

/-- Pure list of nodes visited by `bkProjBuildRaw` along a segment path (with fuel `rem`). -/
noncomputable def bufSegPathList (buf trunk head : List ℕ) (tw W m : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | rem + 1, cur =>
    if cur < m then
      cur :: bufSegPathList buf trunk head tw W m rem (bufNextInSeg buf trunk head tw W m cur)
    else []

/-- Exact bridge: `bufSegPathList` from `h ∈ L.segHeads` with fuel `m` equals `(L.segPath h).map Fin.val`! -/
lemma bufSegPathList_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card)
    {trunk head : List ℕ}
    (htrunk : ∀ u : Fin q.1.1, trunk.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes then 1 else 0)
    (hhead : ∀ u : Fin q.1.1, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) :
    ∀ (fuel : ℕ) (u : Fin q.1.1), u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes →
      q.1.1 - (stateTrunkData q hX'_sub hne hq).T.depth u ≤ fuel →
      bufSegPathList (encodeBKState tw W q) trunk head tw W q.1.1 fuel u.1 =
        ((stateTrunkData q hX'_sub hne hq).segPathAux fuel u).map Fin.val := by
  let L := stateTrunkData q hX'_sub hne hq
  have hlen := encodeBKState_length tw W q
  have hm := q.1.2
  intro fuel
  induction fuel with
  | zero =>
    intro u _ hbd
    change q.1.1 - L.T.depth u ≤ 0 at hbd
    have hlt : L.T.depth u < q.1.1 := by simpa using depth_lt_card L.T u
    wr_omega
  | succ f ih =>
    intro u huK hbd
    change q.1.1 - L.T.depth u ≤ f + 1 at hbd
    simp only [bufSegPathList, u.2, ↓reduceIte, LabeledTrunkData.segPathAux]
    letI : DecidablePred (fun c => ¬ L.IsSegHead c) := Classical.decPred _
    have hpar_eq : ∀ c : Fin q.1.1,
        (encodeBKState tw W q).getD (1 + c.1 * bkNodeWords tw W) 0 = u.1 + 1 ↔ L.T.parent c = some u := by
      intro c
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := c.1) (by wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
        encodeBKState_getElem_par tw W q c.2]
      change (match L.T.parent c with | none => 0 | some p => p.1 + 1) = u.1 + 1 ↔ L.T.parent c = some u
      cases hp : L.T.parent c with
      | none => simp
      | some p => simp [Fin.ext_iff]
    have hcond_iff : ∀ c : Fin q.1.1,
        (trunk.getD c.1 0 = 1 ∧ head.getD c.1 0 = 0 ∧
          (encodeBKState tw W q).getD (1 + c.1 * bkNodeWords tw W) 0 = u.1 + 1) ↔
        c ∈ (L.trunkChildren u).filter (fun x => ¬ L.IsSegHead x) := by
      intro c
      rw [htrunk c, hhead c, hpar_eq c, Finset.mem_filter, L.mem_trunkChildren_iff, ← L.mem_segHeads_iff]
      change ((if c ∈ L.trunkNodes then 1 else 0) = 1 ∧ (if c ∈ L.segHeads then 1 else 0) = 0 ∧ L.T.parent c = some u) ↔
        (L.T.parent c = some u ∧ c ∈ L.trunkNodes) ∧ c ∉ L.segHeads
      by_cases hcK : c ∈ L.trunkNodes <;> by_cases hcs : c ∈ L.segHeads <;> simp [hcK, hcs]
    split_ifs with h1
    · let c := h1.choose
      have hc_mem : c ∈ (L.trunkChildren u).filter (fun x => ¬ L.IsSegHead x) := h1.choose_spec
      have hc_spec := Finset.mem_filter.mp hc_mem
      obtain ⟨hpar_c, hcK⟩ := L.mem_trunkChildren_iff.mp hc_spec.1
      have hdc : L.T.depth c = L.T.depth u + 1 := L.T.depth_eq_succ_of_parent hpar_c
      have hex : ∃ x < q.1.1, trunk.getD x 0 = 1 ∧ head.getD x 0 = 0 ∧
          (encodeBKState tw W q).getD (1 + x * bkNodeWords tw W) 0 = u.1 + 1 :=
        ⟨c.1, c.2, (hcond_iff c).mpr hc_mem⟩
      have hnext_eq : bufNextInSeg (encodeBKState tw W q) trunk head tw W q.1.1 u.1 = c.1 := by
        unfold bufNextInSeg; rw [dite_eq_left hex]
        have hsp := Nat.find_spec hex
        have hfind_mem := (hcond_iff ⟨Nat.find hex, hsp.1⟩).mp hsp.2
        have hfind_spec := Finset.mem_filter.mp hfind_mem
        exact congrArg Fin.val (L.nonSegHead_children_subsingleton u _ c hfind_spec.1 hfind_spec.2 hc_spec.1 hc_spec.2)
      rw [hnext_eq, List.map_cons, ih c hcK (by change q.1.1 - L.T.depth c ≤ f; wr_omega)]
    · have hno : ¬ ∃ x < q.1.1, trunk.getD x 0 = 1 ∧ head.getD x 0 = 0 ∧
          (encodeBKState tw W q).getD (1 + x * bkNodeWords tw W) 0 = u.1 + 1 := by
        rintro ⟨x, hx, hcond⟩
        exact h1 ⟨⟨x, hx⟩, (hcond_iff ⟨x, hx⟩).mp hcond⟩
      have hnext_eq : bufNextInSeg (encodeBKState tw W q) trunk head tw W q.1.1 u.1 = q.1.1 := by
        unfold bufNextInSeg; rw [dite_eq_right hno]
      rw [hnext_eq]
      cases f <;> simp [bufSegPathList]

/-- Pure raw shifted sequence concatenated along a list of nodes `nodes`. -/
def bufRawSeq (buf sub : List ℕ) (tw W addCost : ℕ) (nodes : List ℕ) : List ℕ :=
  nodes.flatMap fun u =>
    let slen := buf.getD (1 + u * bkNodeWords tw W + W + 2) 0
    let s := (buf.drop (1 + u * bkNodeWords tw W + W + 3)).take slen
    let d := projDeltaSum buf sub tw W addCost u (W + 1)
    s.map (· + d)

/-- Walks the segment path from `h` and builds the shifted raw sequence in `praw`, returning its length. -/
wram_def bkProjBuildRaw (nextInSegP nodeDeltaP appendShiftedP : ℕ)
    (pq, tw, W, addCost, psub, ptrunk, phead, h, praw) {
  m := mem[pq]
  cur := h
  rawLen := 0
  while cur < m {
    d := nodeDeltaP(pq, tw, W, addCost, psub, cur)
    rawLen := appendShiftedP(pq, tw, W, cur, d, praw, rawLen)
    cur := nextInSegP(pq, tw, W, ptrunk, phead, cur)
    skip
  }
  return rawLen
}

/-- Precondition guaranteeing that `bufSegPathList` terminates within `rem` steps (hitting `m`). -/
def ValidSegWalk (buf trunk head : List ℕ) (tw W m : ℕ) : ℕ → ℕ → Prop
  | 0, cur => cur = m
  | rem + 1, cur =>
    cur = m ∨ (cur < m ∧ ValidSegWalk buf trunk head tw W m rem (bufNextInSeg buf trunk head tw W m cur))

lemma validSegWalk_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card)
    {trunk head : List ℕ}
    (htrunk : ∀ u : Fin q.1.1, trunk.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes then 1 else 0)
    (hhead : ∀ u : Fin q.1.1, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) :
    ∀ (fuel : ℕ) (u : Fin q.1.1), u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes →
      q.1.1 - (stateTrunkData q hX'_sub hne hq).T.depth u ≤ fuel →
      ValidSegWalk (encodeBKState tw W q) trunk head tw W q.1.1 fuel u.1 := by
  let L := stateTrunkData q hX'_sub hne hq
  have hlen := encodeBKState_length tw W q
  have hm := q.1.2
  intro fuel
  induction fuel with
  | zero =>
    intro u _ hbd
    change q.1.1 - L.T.depth u ≤ 0 at hbd
    have hlt : L.T.depth u < q.1.1 := by simpa using depth_lt_card L.T u
    wr_omega
  | succ f ih =>
    intro u huK hbd
    change q.1.1 - L.T.depth u ≤ f + 1 at hbd
    right; refine ⟨u.2, ?_⟩
    by_cases hex : ∃ c < q.1.1, trunk.getD c 0 = 1 ∧ head.getD c 0 = 0 ∧
        (encodeBKState tw W q).getD (1 + c * bkNodeWords tw W) 0 = u.1 + 1
    · have hnext_eq : bufNextInSeg (encodeBKState tw W q) trunk head tw W q.1.1 u.1 = Nat.find hex := by
        unfold bufNextInSeg; rw [dite_eq_left hex]
      rw [hnext_eq]
      have hsp := Nat.find_spec hex
      let c : Fin q.1.1 := ⟨Nat.find hex, hsp.1⟩
      have hcK : c ∈ L.trunkNodes := by
        have ht1 := hsp.2.1; rw [htrunk c] at ht1
        by_contra hno; rw [ite_eq_right hno] at ht1; wr_omega
      have hpar_c : L.T.parent c = some u := by
        have hp1 := hsp.2.2.2
        have hcM : c.1 < bkMaxNodes W := by have := c.2; wr_omega
        have hc_idx : 1 + c.1 * bkNodeWords tw W < (encodeBKState tw W q).length := by
          rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hcM; unfold bkNodeWords at this ⊢; wr_omega
        rw [List.getD_eq_getElem _ _ hc_idx, encodeBKState_getElem_par tw W q c.2] at hp1
        change (match L.T.parent c with | none => 0 | some p => p.1 + 1) = u.1 + 1 at hp1
        cases hpc : L.T.parent c with
        | none => rw [hpc] at hp1; change 0 = u.1 + 1 at hp1; wr_omega
        | some p => rw [hpc] at hp1; change p.1 + 1 = u.1 + 1 at hp1; exact congrArg some (Fin.ext (by wr_omega))
      have hdc : L.T.depth c = L.T.depth u + 1 := L.T.depth_eq_succ_of_parent hpar_c
      exact ih c hcK (by change q.1.1 - L.T.depth c ≤ f; wr_omega)
    · have hnext_eq : bufNextInSeg (encodeBKState tw W q) trunk head tw W q.1.1 u.1 = q.1.1 := by
        unfold bufNextInSeg; rw [dite_eq_right hex]
      rw [hnext_eq]
      cases f <;> simp [ValidSegWalk]

noncomputable def bkProjBuildRawSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, trunk, head, tw, W, addCost, h) args =>
    let m := buf.getD 0 0
    let R := bkMaxNodes W * (2 * tw + 3)
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (phead : ℕ) (praw : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, ptrunk, phead, h, praw] ∧
        buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧ m ≤ bkMaxNodes W ∧
        trunk.length = m ∧ head.length = m ∧
        ValidSegWalk buf trunk head tw W m m h ∧
        (∀ u < m, buf.getD (1 + u * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 ∧
          ∀ j < buf.getD (1 + u * bkNodeWords tw W + W + 2) 0,
            buf.getD (1 + u * bkNodeWords tw W + W + 3 + j) 0 + (W + 1) < 2 ^ ws) ∧
        R + bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.list ptrunk trunk * Assn.list phead head *
        Assn.block praw R
  post := fun (buf, sub, trunk, head, tw, W, addCost, h) args rawLen =>
    let m := buf.getD 0 0
    let R := bkMaxNodes W * (2 * tw + 3)
    let raw := bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m h)
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (phead : ℕ) (praw : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, ptrunk, phead, h, praw] ∧
        rawLen = raw.length ∧ rawLen ≤ R⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.list ptrunk trunk * Assn.list phead head *
        Assn.list praw raw * Assn.block (praw + rawLen) (R - rawLen)

theorem bkProjBuildRaw_meets {ws : ℕ} {prog : Program} {f nextInSegP nodeDeltaP appendShiftedP : ℕ}
    {Tnx : ℕ → ℕ} {Tdel : ℕ → ℕ} {Tapp : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjBuildRaw nextInSegP nodeDeltaP appendShiftedP))
    (hnx : Meets ws prog nextInSegP ((bkProjNextInSegSpec ws).withCost fun x _ => Tnx (x.1.getD 0 0)))
    (hdel : Meets ws prog nodeDeltaP ((bkProjNodeDeltaSpec ws).withCost fun x _ => Tdel x.2.2.2.1))
    (happ : Meets ws prog appendShiftedP ((bkProjAppendShiftedSpec ws).withCost fun x _ =>
      Tapp (x.1.getD (1 + x.2.2.2.1 * bkNodeWords x.2.1 x.2.2.1 + x.2.2.1 + 2) 0)))
    (happ_mono : ∀ a b, a ≤ b → Tapp a ≤ Tapp b) :
    Meets ws prog f ((bkProjBuildRawSpec ws).withCost fun (buf, _, _, _, tw, W, _, _) _ =>
      let m := buf.getD 0 0
      m * (Tdel W + Tapp (2 * tw + 3) + Tnx m + 42) + 45) := by
  sep_enter ⟨buf, sub, trunk, head, tw, W, addCost, h⟩ with hlen hsub_len hmM htr_len hhd_len hwalk hseqs hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  wr_set m := buf.getD 0 0
  wr_set R := bkMaxNodes W * (2 * tw + 3)
  wr_set fullRaw := bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m h)
  sep_step; sep_step; sep_step
  sep_while (fun (st : ℕ × ℕ × List ℕ × ℕ) =>
    ⟨[pq, tw, W, addCost, psub, ptrunk, phead, h, praw, buf[0]'hlen_pos, st.2.1, st.2.2.1.length, st.2.2.2],
     st.1 ≤ m ∧ ValidSegWalk buf trunk head tw W m st.1 st.2.1 ∧
       st.2.2.1 ++ bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m st.1 st.2.1) = fullRaw ∧
       st.2.2.1.length + st.1 * (2 * tw + 3) ≤ m * (2 * tw + 3),
     st.1 * (Tdel W + Tapp (2 * tw + 3) + Tnx m + 42) + 20,
     [Assn.list pq buf, Assn.list psub sub, Assn.list ptrunk trunk, Assn.list phead head,
      Assn.list praw st.2.2.1, Assn.block (praw + st.2.2.1.length) (R - st.2.2.1.length)]⟩)
    (fun st => st.1) from (m, h, [], 0) with ⟨rem, cur, pref, d0⟩
  · -- `cur < m`
    have hcur_m : cur < m := hget0 ▸ hcond
    have hcur_M : cur < bkMaxNodes W := by dsimp only [m] at hcur_m; wr_omega
    cases rem with
    | zero =>
      exfalso
      have hcur_eq : cur = m := hinv_1
      wr_omega
    | succ rem' =>
      have hwalk_next : ValidSegWalk buf trunk head tw W m rem' (bufNextInSeg buf trunk head tw W m cur) := by
        rcases hinv_1 with hcur_eq | ⟨_, hn⟩
        · exfalso; wr_omega
        · exact hn
      have hslen_le : buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := (hseqs cur hcur_m).1
      have hrem_mul : (rem' + 1) * (2 * tw + 3) = (2 * tw + 3) + rem' * (2 * tw + 3) := by ring
      have hRm : m * (2 * tw + 3) ≤ R := Nat.mul_le_mul_right _ hmM
      have hpref_fit : pref.length + buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0 ≤ R := by wr_omega
      have hd_le := projDeltaSum_le buf sub tw W addCost cur (W + 1)
      have hval_w : ∀ j < buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0,
          buf.getD (1 + cur * bkNodeWords tw W + W + 3 + j) 0 +
            projDeltaSum buf sub tw W addCost cur (W + 1) < 2 ^ ws := fun j hj => by
        have := (hseqs cur hcur_m).2 j hj; wr_omega
      have hTapp_le := happ_mono _ _ hslen_le
      have hmul_c : (rem' + 1) * (Tdel W + Tapp (2 * tw + 3) + Tnx m + 42) =
          (Tdel W + Tapp (2 * tw + 3) + Tnx m + 42) + rem' * (Tdel W + Tapp (2 * tw + 3) + Tnx m + 42) := by
        ring
      wr_set slen := buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0
      wr_set seg := ((buf.drop (1 + cur * bkNodeWords tw W + W + 3)).take slen).map
        (· + projDeltaSum buf sub tw W addCost cur (W + 1))
      have hslen_le' : slen ≤ 2 * tw + 3 := hslen_le
      have hseg_len : seg.length = slen := by
        dsimp only [seg]
        rw [List.length_map, List.length_take, List.length_drop, hlen]
        have := bkNode_end_le_stateWords (tw := tw) (W := W) hcur_M
        unfold bkNodeWords at this ⊢; exact Nat.min_eq_left (by wr_omega)
      sep_apply (show Assn.block (praw + pref.length) (R - pref.length) =
        Assn.block (praw + pref.length) slen * Assn.block (praw + pref.length + slen) (R - (pref.length + slen)) from by
          conv_lhs => rw [show R - pref.length = slen + (R - (pref.length + slen)) by wr_omega, Assn.block_add])
      sep_step -- d := nodeDeltaP(...)
      sep_step -- rawLen := appendShiftedP(...)
      sep_step -- cur := nextInSegP(...)
      rw [hd]
      have happ_list : Assn.list praw pref * Assn.list (praw + pref.length) seg =
          Assn.list praw (pref ++ seg) := by
        rw [Assn.list_append]
      have hlen_app : (pref ++ seg).length = pref.length + slen := by rw [List.length_append, hseg_len]
      have hblk_eq : Assn.block (praw + pref.length + slen) (R - (pref.length + slen)) =
          Assn.block (praw + (pref ++ seg).length) (R - (pref ++ seg).length) := by
        rw [hlen_app, Nat.add_assoc]
      sep_apply happ_list
      sep_apply hblk_eq
      have hraw_eq : (pref ++ seg) ++
          bufRawSeq buf sub tw W addCost
            (bufSegPathList buf trunk head tw W m rem' (bufNextInSeg buf trunk head tw W m cur)) = fullRaw := by
        rw [← hinv_2, List.append_assoc]
        congr 1
        simp only [bufSegPathList, hcur_m, ↓reduceIte, bufRawSeq, List.flatMap_cons]
        rfl
      sep_step -- skip
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup_of_le (rem', bufNextInSeg buf trunk head tw W m cur, pref ++ seg,
          projDeltaSum buf sub tw W addCost cur (W + 1)) le_rfl) le_rfl)
      rw [hcur_1, hrawLen, ← hlen_app]
      sep_entail
      zify at hTapp_le; push_cast; wr_linarith
  · -- `cur ≥ m`: by `ValidSegWalk`, `cur = m` and `bufSegPathList = []`!
    have hcur_ge : m ≤ cur := by rw [← hget0]; wr_omega
    have hnil : bufSegPathList buf trunk head tw W m rem cur = [] := by
      cases rem with
      | zero => rfl
      | succ r' => simp [bufSegPathList, show ¬ cur < m by wr_omega]
    have hpref_eq : pref = fullRaw := by
      rw [← hinv_2, hnil, bufRawSeq, List.flatMap_nil, List.append_nil]
    have hpref_le : pref.length ≤ R := by
      have hRm : m * (2 * tw + 3) ≤ R := Nat.mul_le_mul_right _ hmM
      wr_omega
    rw [hpref_eq] at hpref_le ⊢
    sep_run
  · simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
    rw [mul_comm (Assn.block praw R)]
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by push_cast; wr_linarith)) le_rfl

/-- Computes the encoded parent word (`0` for `i = 0`, else `headIdx[segHead(parent(h))] + 1`)
for projected node `i`. -/
wram_def bkProjNodePar (segHeadP : ℕ) (pq, tw, W, phead, pheadIdx, h, i) {
  if i == 0 {
    return 0
  }
  stride := W + 2 * tw + 6
  p := mem[pq + 1 + h * stride] - 1
  sh := segHeadP(pq, tw, W, phead, p)
  return mem[pheadIdx + sh] + 1
}

def bkProjNodeParSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, head, headIdx, tw, W, h, i) args =>
    let m := buf.getD 0 0
    ⨆ (pq : ℕ) (phead : ℕ) (pheadIdx : ℕ),
      ⌜args = [pq, tw, W, phead, pheadIdx, h, i] ∧
        buf.length = bkStateWords tw W ∧ m ≤ bkMaxNodes W ∧
        head.length = m ∧ (∀ x ∈ head, x ≤ 1) ∧ h < m ∧ headIdx.length = m ∧
        (i ≠ 0 → 1 ≤ buf.getD (1 + h * bkNodeWords tw W) 0 ∧
          ValidSegClimb buf head tw W m m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1) ∧
          bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1) < m ∧
          headIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1)) 0 + 1 < 2 ^ ws) ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list phead head * Assn.list pheadIdx headIdx
  post := fun (buf, head, headIdx, tw, W, h, i) args r =>
    let m := buf.getD 0 0
    ⨆ (pq : ℕ) (phead : ℕ) (pheadIdx : ℕ),
      ⌜args = [pq, tw, W, phead, pheadIdx, h, i] ∧
        r = (if i = 0 then 0
          else headIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1)) 0 + 1)⌝ *
        Assn.list pq buf * Assn.list phead head * Assn.list pheadIdx headIdx

theorem bkProjNodePar_meets {ws : ℕ} {prog : Program} {f segHeadP : ℕ} {Tsh : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjNodePar segHeadP))
    (hsh : Meets ws prog segHeadP ((bkProjSegHeadSpec ws).withCost fun x _ => Tsh x.2.2.2.2.1)) :
    Meets ws prog f ((bkProjNodeParSpec ws).withCost fun (buf, _, _, _, _, _, _) _ =>
      Tsh (buf.getD 0 0) + 50) := by
  sep_enter ⟨buf, head, headIdx, tw, W, h, i⟩ with hlen hmM hhd_len hhd01 hh_m hhi_len hpar_nz hws
  sep_words
  wr_set m := buf.getD 0 0
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  sep_step
  · sep_run
  · obtain ⟨hp_ge1, hclimb, hsh_lt, hsh_w⟩ := hpar_nz hcond
    have hend : 1 + h * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
      rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
    have hp_idx : h * (W + 2 * tw + 6) + 1 < buf.length := by unfold bkNodeWords at hend; wr_omega
    have hp_getD : buf[h * (W + 2 * tw + 6) + 1]'hp_idx = buf.getD (1 + h * bkNodeWords tw W) 0 := by
      rw [← List.getD_eq_getElem _ _ hp_idx]; congr 1; unfold bkNodeWords; wr_omega
    sep_step -- skip
    sep_step; subst hstride
    sep_step -- p := mem[...] - 1
    rw [hp_getD] at hp_1
    have hclimb_p : ValidSegClimb buf head tw W (buf.getD 0 0) m p := by rw [hp_1]; exact hclimb
    sep_step from (buf, head, tw, W, m, p) -- sh := segHeadP(...)
    wr_set shV := bufSegHeadAux buf head tw W m p
    have hsh_eq : shV = bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1) := by
      dsimp only [shV]; rw [hp_1]
    have hsh_lt' : shV < headIdx.length := by rw [hhi_len, hsh_eq]; exact hsh_lt
    have hval_getD : headIdx[shV]'hsh_lt' = headIdx.getD shV 0 := (List.getD_eq_getElem _ _ hsh_lt').symm
    have hval_w : headIdx[shV]'hsh_lt' + 1 < 2 ^ ws := by rw [hval_getD, hsh_eq]; exact hsh_w
    sep_run

/-- Straight-line (0-loop, 0-branch) node writer for projected node `i < m'`: writes the entire
`bkNodeWords tw W`-word node record (`par, alpha, seqLen, seq`) into `pnode`. -/
wram_def bkProjWriteNode (fillP nodeParP writeAlphaP buildRawP typSeqP copySliceP : ℕ)
    (pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, i, pnode, praw, ptmp, ptyp) {
  h := mem[pheads + i]
  parW := nodeParP(pq, tw, W, phead, pheadIdx, h, i)
  mem[pnode] := parW
  _r := writeAlphaP(pq, tw, W, psub, h, pnode)
  rawLen := buildRawP(pq, tw, W, addCost, psub, ptrunk, phead, h, praw)
  outLen := typSeqP(praw, rawLen, ptmp, ptyp)
  mem[pnode + W + 2] := outLen
  _r := fillP(pnode + W + 3, 2 * tw + 3, 0)
  _r := copySliceP(ptyp, 0, pnode + W + 3, 0, outLen)
  return 0
}

/-- Pure buffer-level specification of the `bkNodeWords tw W` words written by `bkProjWriteNode`. -/
noncomputable def projWrittenNode (buf sub trunk head heads headIdx : List ℕ)
    (tw W addCost i : ℕ) : List ℕ :=
  let m := buf.getD 0 0
  let h := heads.getD i 0
  let parWord :=
    if i = 0 then 0
    else headIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1)) 0 + 1
  let alphaWords := projAlphaList buf sub tw W h (W + 1)
  let raw := bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m h)
  let tseq := typicalSeq raw
  [parWord] ++ alphaWords ++ [tseq.length] ++ (List.range (2 * tw + 3)).map (fun j => tseq.getD j 0)

/-- Helper: copying `tseq` of length `outLen ≤ cap` into `List.replicate cap 0` at offset `0`
yields `(List.range cap).map (fun j => tseq.getD j 0)`. -/
lemma copySlice_into_zeros {tseq : List ℕ} {cap : ℕ} (hle : tseq.length ≤ cap) :
    (List.replicate cap 0).take 0 ++ ((tseq.drop 0).take tseq.length ++ (List.replicate cap 0).drop (0 + tseq.length)) =
      (List.range cap).map (fun j => tseq.getD j 0) := by
  simp only [List.take_zero, List.nil_append, List.drop_zero, List.take_length, Nat.zero_add,
    List.drop_replicate]
  apply List.ext_getElem (by simp; wr_omega)
  intro j hj1 hj2
  have hjc : j < cap := by simp at hj2; exact hj2
  simp only [List.getElem_map, List.getElem_range]
  by_cases hjl : j < tseq.length
  · rw [List.getElem_append_left hjl, List.getD_eq_getElem _ _ hjl]
  · rw [List.getElem_append_right (by wr_omega), List.getElem_replicate, List.getD_eq_default _ _ (by wr_omega)]

noncomputable def bkProjWriteNodeSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, trunk, head, heads, headIdx, tw, W, addCost, i) args =>
    let m := buf.getD 0 0
    let R := bkMaxNodes W * (2 * tw + 3)
    let h := heads.getD i 0
    let raw := bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m h)
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ)
      (pnode : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, i, pnode, praw, ptmp, ptyp] ∧
        buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧
        (∀ k < W + 1, sub.getD k 0 ≤ 1) ∧ m ≤ bkMaxNodes W ∧
        trunk.length = m ∧ head.length = m ∧ (∀ x ∈ head, x ≤ 1) ∧
        i < heads.length ∧ h < m ∧ headIdx.length = m ∧
        (∀ k < W + 1, buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 ≤ 1) ∧
        (i ≠ 0 → 1 ≤ buf.getD (1 + h * bkNodeWords tw W) 0 ∧
          ValidSegClimb buf head tw W m m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1) ∧
          bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1) < m ∧
          headIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + h * bkNodeWords tw W) 0 - 1)) 0 + 1 < 2 ^ ws) ∧
        ValidSegWalk buf trunk head tw W m m h ∧
        (∀ u < m, buf.getD (1 + u * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 ∧
          ∀ j < buf.getD (1 + u * bkNodeWords tw W + W + 2) 0,
            buf.getD (1 + u * bkNodeWords tw W + W + 3 + j) 0 + (W + 1) < 2 ^ ws) ∧
        (typicalSeq raw).length ≤ 2 * tw + 3 ∧
        R + bkStateWords tw W + 32 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.list ptrunk trunk * Assn.list phead head *
        Assn.list pheads heads * Assn.list pheadIdx headIdx *
        Assn.block pnode (bkNodeWords tw W) * Assn.block praw R * Assn.block ptmp R * Assn.block ptyp (R + 2)
  post := fun (buf, sub, trunk, head, heads, headIdx, tw, W, addCost, i) args r =>
    let R := bkMaxNodes W * (2 * tw + 3)
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ)
      (pnode : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, i, pnode, praw, ptmp, ptyp] ∧
        r = 0⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.list ptrunk trunk * Assn.list phead head *
        Assn.list pheads heads * Assn.list pheadIdx headIdx *
        Assn.list pnode (projWrittenNode buf sub trunk head heads headIdx tw W addCost i) *
        Assn.block praw R * Assn.block ptmp R * Assn.block ptyp (R + 2)

theorem bkProjWriteNode_meets {ws : ℕ} {prog : Program}
    {f fillP nodeParP writeAlphaP buildRawP typSeqP copySliceP : ℕ}
    {Tfill : ℕ → ℕ} {Tnp : ℕ → ℕ} {Twa : ℕ → ℕ} {Tbr : ℕ → ℕ → ℕ → ℕ}
    {Ttyp : ℕ → ℕ} {Tcopy : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjWriteNode fillP nodeParP writeAlphaP buildRawP typSeqP copySliceP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hnp : Meets ws prog nodeParP ((bkProjNodeParSpec ws).withCost fun x _ => Tnp (x.1.getD 0 0)))
    (hwa : Meets ws prog writeAlphaP ((bkProjWriteAlphaSpec ws).withCost fun x _ => Twa x.2.2.2.1))
    (hbr : Meets ws prog buildRawP ((bkProjBuildRawSpec ws).withCost fun x _ =>
      Tbr (x.1.getD 0 0) x.2.2.2.2.1 x.2.2.2.2.2.1))
    (htyp : Meets ws prog typSeqP ((typSeqSpec ws).withCost fun x _ => Ttyp x.1.length))
    (hcopy : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcopy x.2.2.2.2))
    (htyp_mono : ∀ a b, a ≤ b → Ttyp a ≤ Ttyp b)
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b) :
    Meets ws prog f ((bkProjWriteNodeSpec ws).withCost fun (buf, _, _, _, _, _, tw, W, _, _) _ =>
      let m := buf.getD 0 0
      let R := bkMaxNodes W * (2 * tw + 3)
      Tnp m + Twa W + Tbr m tw W + Ttyp R + Tfill (2 * tw + 3) + Tcopy (2 * tw + 3) + 180) := by
  sep_enter ⟨buf, sub, trunk, head, heads, headIdx, tw, W, addCost, i⟩ with
    hlen hsub_len hsub01 hmM htr_len hhd_len hhd01 hi_h hh_m hhi_len ha01 hpar_nz hwalk hseqs htseq_le hws
  sep_words
  wr_set m := buf.getD 0 0
  wr_set R := bkMaxNodes W * (2 * tw + 3)
  have hh_getD : heads[i]'hi_h = heads.getD i 0 := (List.getD_eq_getElem _ _ hi_h).symm
  have hh_m' : heads[i]'hi_h < m := by rw [hh_getD]; exact hh_m
  have hsplit_node : Assn.block pnode (bkNodeWords tw W) =
      (⨆ x0 : ℕ, pnode ↦ x0) * Assn.block (pnode + 1) (W + 1) *
      (⨆ xl : ℕ, (pnode + W + 2) ↦ xl) *
      (⨆ initS : List ℕ, ⌜initS.length = 2 * tw + 3⌝ * Assn.list (pnode + W + 3) initS) := by
    wr_set w1 := W + 1
    wr_set s1 := 2 * tw + 3
    have h1 : bkNodeWords tw W = 1 + (w1 + (1 + s1)) := by dsimp only [w1, s1]; unfold bkNodeWords; wr_omega
    have hblk : Assn.block pnode (1 + (w1 + (1 + s1))) =
        Assn.block pnode 1 * (Assn.block (pnode + 1) w1 *
          (Assn.block (pnode + 1 + w1) 1 * Assn.block (pnode + 1 + w1 + 1) s1)) := by
      rw [Assn.block_add]; congr 1
      rw [Assn.block_add]; congr 1
      rw [Assn.block_add]
    rw [h1, hblk]
    have hpt1 : Assn.block pnode 1 = ⨆ x0 : ℕ, pnode ↦ x0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.block_succ]; simp
    have hpt2 : Assn.block (pnode + 1 + w1) 1 = ⨆ xl : ℕ, (pnode + W + 2) ↦ xl := by
      rw [show pnode + 1 + w1 = pnode + W + 2 by dsimp only [w1]; wr_omega, show (1 : ℕ) = 0 + 1 from rfl, Assn.block_succ]; simp
    have hpt3 : Assn.block (pnode + 1 + w1 + 1) s1 =
        ⨆ initS : List ℕ, ⌜initS.length = 2 * tw + 3⌝ * Assn.list (pnode + W + 3) initS := by
      rw [show pnode + 1 + w1 + 1 = pnode + W + 3 by dsimp only [w1]; wr_omega]; rfl
    rw [hpt1, hpt2, hpt3]; dsimp only [w1, s1]; ac_rfl
  sep_apply hsplit_node
  sep_step -- h := mem[pheads + i]
  have hpar_nz' : i ≠ 0 → 1 ≤ buf.getD (1 + heads[i]'hi_h * bkNodeWords tw W) 0 ∧
      ValidSegClimb buf head tw W m m (buf.getD (1 + heads[i]'hi_h * bkNodeWords tw W) 0 - 1) ∧
      bufSegHeadAux buf head tw W m (buf.getD (1 + heads[i]'hi_h * bkNodeWords tw W) 0 - 1) < m ∧
      headIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + heads[i]'hi_h * bkNodeWords tw W) 0 - 1)) 0 + 1 < 2 ^ ws := by
    simpa [hh_getD] using hpar_nz
  sep_step -- parW := nodeParP(...)
  sep_step -- mem[pnode] := parW
  have ha01' : ∀ k < W + 1, buf.getD (1 + heads[i]'hi_h * bkNodeWords tw W + 1 + k) 0 ≤ 1 := by
    simpa [hh_getD] using ha01
  sep_step -- writeAlphaP(...)
  have hwalk' : ValidSegWalk buf trunk head tw W m m (heads[i]'hi_h) := by simpa [hh_getD] using hwalk
  sep_step -- rawLen := buildRawP(...)
  wr_set raw := bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m (heads[i]'hi_h))
  have hraw_le : raw.length ≤ R := h_2
  have htyp_le := htyp_mono _ _ hraw_le
  sep_apply (show Assn.block ptmp R = Assn.block ptmp raw.length * Assn.block (ptmp + raw.length) (R - raw.length) from by
    conv_lhs => rw [show R = raw.length + (R - raw.length) by wr_omega, Assn.block_add])
  sep_apply (show Assn.block ptyp (R + 2) = Assn.block ptyp (raw.length + 2) * Assn.block (ptyp + (raw.length + 2)) (R + 2 - (raw.length + 2)) from by
    conv_lhs => rw [show R + 2 = (raw.length + 2) + (R + 2 - (raw.length + 2)) by wr_omega, Assn.block_add])
  sep_step -- outLen := typSeqP(...)
  have hts_len_le : (typicalSeq raw).length ≤ 2 * tw + 3 := by simpa [raw, hh_getD] using htseq_le
  have hcopy_le := hcopy_mono _ _ hts_len_le
  sep_step -- mem[pnode + W + 2] := outLen
  sep_step -- fillP(...)
  rw [h]
  sep_step -- copySliceP(...)
  sep_apply (list_block_le_block (m := raw.length) (cap := R) rfl hraw_le)
  sep_apply (block_merge_le (p := ptmp) (m := raw.length) (cap := R) hraw_le)
  sep_apply (list_block_le_block (m := (typicalSeq raw).length) (cap := raw.length + 2) rfl (by wr_omega))
  sep_apply (block_merge_le (p := ptyp) (m := raw.length + 2) (cap := R + 2) (by wr_omega))
  rw [houtLen]
  have hnode_eq : (pnode ↦ parW) * Assn.list (pnode + 1) (projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1)) *
      ((pnode + W + 2) ↦ (typicalSeq raw).length) *
      Assn.list (pnode + W + 3) ((List.replicate (2 * tw + 3) 0).take 0 ++
        (((typicalSeq raw).drop 0).take (typicalSeq raw).length ++
          (List.replicate (2 * tw + 3) 0).drop (0 + (typicalSeq raw).length))) =
      Assn.list pnode (projWrittenNode buf sub trunk head heads headIdx tw W addCost i) := by
    rw [copySlice_into_zeros hts_len_le]
    have h1 : (pnode ↦ parW) * Assn.list (pnode + 1) (projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1)) =
        Assn.list pnode ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1)) := by
      rw [← Assn.list_singleton, show pnode + 1 = pnode + [parW].length from rfl, ← Assn.list_append]
    have h2 : Assn.list pnode ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1)) *
        ((pnode + W + 2) ↦ (typicalSeq raw).length) =
        Assn.list pnode ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1) ++ [(typicalSeq raw).length]) := by
      have hl : ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1)).length = W + 2 := by
        simp [projAlphaList_length]
      rw [show pnode + W + 2 = pnode + ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1)).length by wr_omega,
        ← Assn.list_singleton, ← Assn.list_append]
    have h3 : Assn.list pnode ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1) ++ [(typicalSeq raw).length]) *
        Assn.list (pnode + W + 3) ((List.range (2 * tw + 3)).map fun j => (typicalSeq raw).getD j 0) =
        Assn.list pnode (projWrittenNode buf sub trunk head heads headIdx tw W addCost i) := by
      have hl : ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1) ++ [(typicalSeq raw).length]).length = W + 3 := by
        simp [projAlphaList_length]
      rw [show pnode + W + 3 = pnode + ([parW] ++ projAlphaList buf sub tw W (heads[i]'hi_h) (W + 1) ++ [(typicalSeq raw).length]).length by wr_omega,
        ← Assn.list_append]
      simp only [projWrittenNode, hparW, raw, hh_getD, m]
    rw [h1, h2, h3]
  sep_apply hnode_eq
  sep_run
  have htyp_z : (Ttyp raw.length : ℤ) ≤ (Ttyp R : ℤ) := by exact_mod_cast htyp_le
  have hcopy_z : (Tcopy (typicalSeq raw).length : ℤ) ≤ (Tcopy (2 * tw + 3) : ℤ) := by exact_mod_cast hcopy_le
  dsimp only [m]
  push_cast
  wr_linarith
  -- sequence array pointer fits in a word
  have := List.length_replicate (n := 2 * tw + 3) (a := 0)
  wr_omega

end WramBKProjNode

/-! ## Section 3: Full Projection Assembly (`bkProject` and `bkProjectMod`) -/

section WramBKProjectAssembly

/-- Encoding the empty characteristic state produces `bkStateWords tw W` zero words. -/
lemma encodeBKState_empty (tw W : ℕ) :
    encodeBKState tw W (emptyBKState tw W) = List.replicate (bkStateWords tw W) 0 := by
  have hflat : ∀ n : ℕ, ((List.range n).flatMap fun j =>
      if hj : j < (emptyBKState tw W).1.1 then
        encodeBKNode tw W (((emptyBKState tw W).2.parent ⟨j, hj⟩).map Fin.val)
          ((emptyBKState tw W).2.alpha ⟨j, hj⟩) ((emptyBKState tw W).2.seq ⟨j, hj⟩).1
      else zeroBKNode tw W) = List.replicate (n * bkNodeWords tw W) 0 := by
    intro n; induction n with
    | zero => simp
    | succ n' ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      have hnot : ¬ n' < (emptyBKState tw W).1.1 := by simp [emptyBKState]
      rw [dif_neg hnot]
      simp only [zeroBKNode, ← List.replicate_add]
      congr 1; ring
  unfold encodeBKState
  rw [hflat (bkMaxNodes W)]
  change [0] ++ List.replicate (bkMaxNodes W * bkNodeWords tw W) 0 = List.replicate (1 + bkMaxNodes W * bkNodeWords tw W) 0
  rw [show 1 + bkMaxNodes W * bkNodeWords tw W = (bkMaxNodes W * bkNodeWords tw W) + 1 by wr_omega,
    List.replicate_succ]; rfl

private lemma idxOf_map_val {m : ℕ} (l : List (Fin m)) (u : Fin m) :
    (l.map Fin.val).idxOf u.1 = l.idxOf u := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : a = u
    · subst h; simp
    · have hv : a.1 ≠ u.1 := fun heq => h (Fin.ext heq)
      simp [beq_iff_eq, h, hv, ih]

/-- Exact node-level bridge: `projWrittenNode` equals `encodeBKNode` of node `i` of
`projectCharModel tw W (addCost ≠ 0) q B X' hX'_sub hq`. -/
lemma projWrittenNode_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card)
    (addCost : ℕ) {trunk head heads hIdx : List ℕ}
    (htrunk : ∀ u : Fin q.1.1, trunk.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes then 1 else 0)
    (hhead : ∀ u : Fin q.1.1, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0)
    (hheads : heads = (orderedSegHeads (stateTrunkData q hX'_sub hne hq)).map Fin.val)
    (hhIdx : ∀ u < q.1.1, head.getD u 0 = 1 → hIdx.getD u 0 = heads.idxOf u)
    {i : ℕ} (hi : i < (projectCharModel tw W (decide (addCost ≠ 0)) q B X' hX'_sub hq).1.1) :
    let q' := projectCharModel tw W (decide (addCost ≠ 0)) q B X' hX'_sub hq
    projWrittenNode (encodeBKState tw W q) (subIndicator W B X') trunk head heads hIdx tw W addCost i =
      encodeBKNode tw W ((q'.2.parent ⟨i, hi⟩).map Fin.val) (q'.2.alpha ⟨i, hi⟩) (q'.2.seq ⟨i, hi⟩).1 := by
  dsimp only
  revert hi
  unfold projectCharModel
  rw [dif_pos hne]
  intro hi
  let L := stateTrunkData q hX'_sub hne hq
  let bAdd : Bool := decide (addCost ≠ 0)
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
  have hq2 := hq.2; simp only [hB_ne, ↓reduceDIte] at hq2
  have hq_alpha : ∀ u : Fin q.1.1, ∀ x ∈ q.2.alpha u, x.1 < B.card :=
    fun u => (hq2.choose_spec.choose_spec.1 u).1
  have hi_card : i < L.segHeads.card := hi
  have hi_ord : i < (orderedSegHeads L).length := by rw [orderedSegHeads_length]; exact hi_card
  have hbuf_len := encodeBKState_length tw W q
  have h0 : (encodeBKState tw W q).getD 0 0 = q.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hbuf_len]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q
  let hFin : {u : Fin q.1.1 // u ∈ L.segHeads} := (orderedHeadEquiv L).symm ⟨i, hi_card⟩
  have hh_val : heads.getD i 0 = hFin.1.1 := by
    rw [hheads, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi_ord), List.getElem_map]
    rfl
  have hidxOf_val : ∀ u : Fin q.1.1, heads.idxOf u.1 = (orderedSegHeads L).idxOf u := fun u => by
    rw [hheads]; exact idxOf_map_val (orderedSegHeads L) u
  -- 1. Parent word equality
  have hpar_eq : (if i = 0 then 0
      else hIdx.getD (bufSegHeadAux (encodeBKState tw W q) head tw W q.1.1
        ((encodeBKState tw W q).getD (1 + hFin.1.1 * bkNodeWords tw W) 0 - 1)) 0 + 1) =
      match ((L.headParent hFin).map (orderedHeadEquiv L)).map Fin.val with | none => 0 | some p => p + 1 := by
    by_cases hi0 : i = 0
    · subst hi0
      have hh0 : hFin = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := by
        dsimp only [hFin]; rw [Equiv.symm_apply_eq]; exact (orderedHeadEquiv_root L).symm
      rw [hh0]; simp [LabeledTrunkData.headParent]
    · have hh_ne_r : hFin.1 ≠ L.trunkRoot := by
        intro heq
        have h1 : hFin = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := Subtype.ext heq
        have h2 := congrArg (orderedHeadEquiv L) h1
        rw [Equiv.apply_symm_apply, orderedHeadEquiv_root] at h2
        exact hi0 (congrArg Fin.val h2)
      have hhK : hFin.1 ∈ L.trunkNodes := (L.mem_segHeads_iff.mp hFin.2).1
      have hpar_ne := L.parent_ne_none_of_mem_trunkNodes hhK hh_ne_r
      cases hpu : L.T.parent hFin.1 with
      | none => exact absurd hpu hpar_ne
      | some p =>
        have hpK : p ∈ L.trunkNodes := L.parent_mem_trunkNodes hhK hh_ne_r hpu
        have hpar_buf : (encodeBKState tw W q).getD (1 + hFin.1.1 * bkNodeWords tw W) 0 = p.1 + 1 := by
          rw [List.getD_eq_getElem _ _ (by rw [hbuf_len]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := hFin.1.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
            encodeBKState_getElem_par tw W q hFin.1.2]
          change (match L.T.parent hFin.1 with | none => 0 | some x => x.1 + 1) = p.1 + 1
          rw [hpu]
        have hdep_le : L.T.depth p ≤ q.1.1 := by have := depth_lt_card L.T p; simp at this; wr_omega
        have hseg_eq : bufSegHeadAux (encodeBKState tw W q) head tw W q.1.1
            ((encodeBKState tw W q).getD (1 + hFin.1.1 * bkNodeWords tw W) 0 - 1) = (L.segHead p).1 := by
          rw [hpar_buf, Nat.add_sub_cancel]
          exact bufSegHeadAux_encodeBKState q hX'_sub hne hq hhead q.1.1 p hpK hdep_le
        have hsh_mem : L.segHead p ∈ L.segHeads := (L.segHead_spec hpK).1
        have hsh_h1 : head.getD (L.segHead p).1 0 = 1 := by rw [hhead, ite_eq_left hsh_mem]
        have hhhp : L.headParent hFin = some ⟨L.segHead p, hsh_mem⟩ :=
          L.headParent_eq_some hh_ne_r hpu
        rw [ite_eq_right hi0, hseg_eq, hhIdx (L.segHead p).1 (L.segHead p).2 hsh_h1,
          hidxOf_val (L.segHead p), hhhp]
        rfl
  -- 2. Alpha list equality
  have halpha_eq : projAlphaList (encodeBKState tw W q) (subIndicator W B X') tw W hFin.1.1 (W + 1) =
      (List.finRange (W + 1)).map (fun k => if k ∈ encodeBnd (W := W) L.X (L.α hFin.1) then 1 else 0) :=
    projAlphaList_encodeBKState q hq.1 hX'_sub hq_alpha hFin.1.2
  -- 3. Raw sequence equality
  have hraw_eq : bufRawSeq (encodeBKState tw W q) (subIndicator W B X') tw W addCost
      (bufSegPathList (encodeBKState tw W q) trunk head tw W q.1.1 q.1.1 hFin.1.1) =
      (L.segPath hFin.1).flatMap (fun u =>
        (q.2.seq u).1.map (· + if bAdd then (decodeBnd B (q.2.alpha u) \ X').card else 0)) := by
    have hpath := bufSegPathList_encodeBKState q hX'_sub hne hq htrunk hhead q.1.1 hFin.1
      (L.mem_segHeads_iff.mp hFin.2).1 (by wr_omega)
    have hseg_def : L.segPathAux q.1.1 hFin.1 = L.segPath hFin.1 := by
      simp [LabeledTrunkData.segPath]
    rw [hpath, hseg_def, bufRawSeq, List.flatMap_map]
    apply List.flatMap_congr
    intro u _
    have hseq_slice : ((encodeBKState tw W q).drop (1 + u.1 * bkNodeWords tw W + W + 3)).take
        ((encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W + W + 2) 0) = (q.2.seq u).1 := by
      have hslen_eq : (encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W + W + 2) 0 = (q.2.seq u).1.length := by
        rw [List.getD_eq_getElem _ _ (by rw [hbuf_len]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_seqLen tw W q u.2
      rw [hslen_eq]
      exact encodeBKState_slice_seq tw W q u.2
    have hdel_eq := projDeltaSum_encodeBKState q hq.1 hX'_sub hq_alpha addCost u.2
    dsimp only
    rw [hseq_slice, hdel_eq]
    by_cases ha0 : addCost = 0 <;> simp [bAdd, ha0]
  -- 4. Combine into `encodeBKNode`
  simp only [projWrittenNode, encodeBKNode, h0, hh_val, hpar_eq, halpha_eq, hraw_eq]
  simp only [List.append_assoc]
  rfl

/-- 0-loop trunk-marking orchestrator: runs `bkAncMat`, `bkProjMarkTerms`, `bkProjTrunkRoot`,
`bkProjMarkTrunk`, `bkProjMarkCrit`, `bkProjMarkHeads`, `bkProjOrderHeads` and returns `m'`. -/
wram_def bkProjMarkAll (ancMatP markTermsP trunkRootP markTrunkP markCritP markHeadsP orderHeadsP : ℕ)
    (pq, tw, W, psub, panc, pterm, ptrunk, pcrit, phead, pheads, pheadIdx) {
  m := mem[pq]
  _ok := ancMatP(pq, tw, W, panc)
  _r := markTermsP(pq, tw, W, psub, pterm)
  r := trunkRootP(m, panc, pterm)
  _r := markTrunkP(m, panc, pterm, r, ptrunk)
  _r := markCritP(pq, tw, W, pterm, ptrunk, pcrit)
  _r := markHeadsP(pq, tw, W, psub, ptrunk, pcrit, phead)
  cnt := orderHeadsP(m, r, phead, pheads, pheadIdx)
  return cnt
}

noncomputable def bkProjMarkAllSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × Finset ℕ × Finset ℕ) where
  pre := fun ⟨tw, W, q, B, X'⟩ args =>
    let m := q.1.1
    ⨆ (pq : ℕ) (psub : ℕ) (panc : ℕ) (pterm : ℕ) (ptrunk : ℕ) (pcrit : ℕ)
      (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ),
      ⌜args = [pq, tw, W, psub, panc, pterm, ptrunk, pcrit, phead, pheads, pheadIdx] ∧
        X' ⊆ B ∧ X'.Nonempty ∧ q.IsValid B.card ∧
        bkStateWords tw W + bkMaxNodes W * bkMaxNodes W + 16 < 2 ^ ws⌝ *
        Assn.list pq (encodeBKState tw W q) * Assn.list psub (subIndicator W B X') *
        Assn.block panc (m * m) * Assn.block pterm m * Assn.block ptrunk m *
        Assn.block pcrit m * Assn.block phead m * Assn.block pheads m * Assn.block pheadIdx m
  post := fun ⟨tw, W, q, B, X'⟩ args cnt =>
    let m := q.1.1
    ⨆ (pq : ℕ) (psub : ℕ) (panc : ℕ) (pterm : ℕ) (ptrunk : ℕ) (pcrit : ℕ)
      (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ)
      (anc : List ℕ) (term : List ℕ) (trunk : List ℕ) (crit : List ℕ)
      (head : List ℕ) (heads : List ℕ) (hIdx : List ℕ),
      ⌜args = [pq, tw, W, psub, panc, pterm, ptrunk, pcrit, phead, pheads, pheadIdx] ∧
        anc.length = m * m ∧ term.length = m ∧ trunk.length = m ∧ crit.length = m ∧
        head.length = m ∧ hIdx.length = m ∧ cnt = heads.length ∧ cnt ≤ m ∧
        (∀ u < m, head.getD u 0 = 1 → hIdx.getD u 0 = heads.idxOf u) ∧
        (∀ x ∈ head, x ≤ 1) ∧
        ∀ (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card),
          (∀ u : Fin m, trunk.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes then 1 else 0) ∧
          (∀ u : Fin m, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) ∧
          heads = (orderedSegHeads (stateTrunkData q hX'_sub hne hq)).map Fin.val⌝ *
        Assn.list pq (encodeBKState tw W q) * Assn.list psub (subIndicator W B X') *
        Assn.list panc anc * Assn.list pterm term * Assn.list ptrunk trunk *
        Assn.list pcrit crit * Assn.list phead head * Assn.list pheads heads *
        Assn.block (pheads + cnt) (m - cnt) * Assn.list pheadIdx hIdx

theorem bkProjMarkAll_meets {ws : ℕ} {prog : Program}
    {f ancMatP markTermsP trunkRootP markTrunkP markCritP markHeadsP orderHeadsP : ℕ}
    {Tanc Ttr Tmt Tmc Tord : ℕ → ℕ} {Tmte Tmh : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjMarkAll ancMatP markTermsP trunkRootP markTrunkP markCritP markHeadsP orderHeadsP))
    (hanc : Meets ws prog ancMatP ((bkAncMatSpec ws).withCost fun x _ => Tanc (x.1.getD 0 0)))
    (hmte : Meets ws prog markTermsP ((bkProjMarkTermsSpec ws).withCost fun x _ => Tmte (x.1.getD 0 0) x.2.2.2))
    (htr : Meets ws prog trunkRootP ((bkProjTrunkRootSpec ws).withCost fun x _ => Ttr x.2.2))
    (hmt : Meets ws prog markTrunkP ((bkProjMarkTrunkSpec ws).withCost fun x _ => Tmt x.2.2.1))
    (hmc : Meets ws prog markCritP ((bkProjMarkCritSpec ws).withCost fun x _ => Tmc (x.1.getD 0 0)))
    (hmh : Meets ws prog markHeadsP ((bkProjMarkHeadsSpec ws).withCost fun x _ => Tmh (x.1.getD 0 0) x.2.2.2.2.2))
    (hord : Meets ws prog orderHeadsP ((bkProjOrderHeadsSpec ws).withCost fun x _ => Tord x.2.1)) :
    Meets ws prog f ((bkProjMarkAllSpec ws).withCost fun ⟨_, W, q, _, _⟩ _ =>
      let m := q.1.1
      Tanc m + Tmte m W + Ttr m + Tmt m + Tmc m + Tmh m W + Tord m + 120) := by
  sep_enter ⟨tw, W, q, B, X'⟩ with hX'_sub hne hq hws
  sep_words
  wr_set buf := encodeBKState tw W q
  wr_set sub := subIndicator W B X'
  wr_set m := q.1.1
  wr_set L := stateTrunkData q hX'_sub hne hq
  have hbuf_len : buf.length = bkStateWords tw W := encodeBKState_length tw W q
  have hsub_len : sub.length = W + 1 := subIndicator_length W B X'
  have hlen_pos : 0 < buf.length := by rw [hbuf_len]; unfold bkStateWords; wr_omega
  have h0_elem : buf[0]'hlen_pos = m := encodeBKState_getElem_zero tw W q
  have h0_getD : buf.getD 0 0 = m := by rw [List.getD_eq_getElem _ _ hlen_pos, h0_elem]
  have hmM : m ≤ bkMaxNodes W := Nat.lt_succ_iff.mp q.1.2
  have htree := stateTrunkData_tree_eq q hX'_sub hne hq
  have hm_pos : 0 < m := htree.1
  have hpb : BufParBounds buf (bkNodeWords tw W) m := stateTrunkData_bufParBounds q hX'_sub hne hq
  have hroot : BufIsRooted buf tw W := stateTrunkData_bufIsRooted q hX'_sub hne hq
  have hbr := projArrays_bridge q hX'_sub hne hq
  obtain ⟨hanc01, hterm_br, hr_br, htrunk_br, hcrit_br, hhead_br, hord_br⟩ := hbr
  sep_step -- m := mem[pq]
  rw [h0_elem]
  sep_step -- _ok := ancMatP(...)
  sep_apply (show (if (if BufIsRooted buf tw W then 1 else 0) = 1 then
      Assn.list panc (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) (buf.getD 0 0)
        (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2
    else Assn.block panc (buf.getD 0 0 * buf.getD 0 0)) =
      Assn.list panc (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2 from by
    rw [ite_eq_left hroot, if_pos rfl, h0_getD])
  sep_step -- markTermsP
  -- rewrite `buf.getD 0 0` to `m` in the postcondition
  rw [h0_getD]
  have hanc_len : (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2.length = m * m := by
    rw [ancMatLoop_length, List.length_replicate]
  have hterm_len : (projTermList buf sub tw W m).length = m := by simp [projTermList]
  have hm2_ws : m * m + 16 < 2 ^ ws := by
    have : m * m ≤ bkMaxNodes W * bkMaxNodes W := Nat.mul_le_mul hmM hmM
    wr_omega
  sep_step -- r := trunkRootP(...)
  subst hr
  have hr_eq_br : (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
      (projTermList buf sub tw W m) m m).1 = L.trunkRoot.1 := hr_br
  have hr_lt : (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
      (projTermList buf sub tw W m) m m).1 < m := by rw [hr_eq_br]; exact L.trunkRoot.2
  sep_step -- markTrunkP
  have htrunk_len : (projTrunkList (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
      (projTermList buf sub tw W m) m
      (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
        (projTermList buf sub tw W m) m m).1 m).length = m := by simp [projTrunkList]
  have htrunk01 : ∀ x ∈ projTrunkList (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
      (projTermList buf sub tw W m) m
      (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
        (projTermList buf sub tw W m) m m).1 m, x ≤ 1 := by
    intro x hx; simp only [projTrunkList, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩; split_ifs <;> wr_omega
  sep_step -- markCritP
  rw [h0_getD]
  have hcrit_len : (projCritList buf (projTermList buf sub tw W m)
      (projTrunkList (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
        (projTermList buf sub tw W m) m
        (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
          (projTermList buf sub tw W m) m m).1 m) tw W m).length = m := by simp [projCritList]
  sep_step -- markHeadsP
  rw [h0_getD]
  wr_set head := projHeadList buf sub
    (projTrunkList (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
      (projTermList buf sub tw W m) m
      (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
        (projTermList buf sub tw W m) m m).1 m)
    (projCritList buf (projTermList buf sub tw W m)
      (projTrunkList (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
        (projTermList buf sub tw W m) m
        (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
          (projTermList buf sub tw W m) m m).1 m) tw W m) tw W m
  have hhead_len : head.length = m := by simp [head, projHeadList]
  have hhead_r1 : head.getD (projRootLoop (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
      (projTermList buf sub tw W m) m m).1 0 = 1 := by
    rw [hr_eq_br, hhead_br L.trunkRoot, ite_eq_left L.trunkRoot_mem_segHeads]
  have hhead01 : ∀ x ∈ head, x ≤ 1 := by
    intro x hx; simp only [head, projHeadList, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩; split_ifs <;> wr_omega
  have hm_ws : m + 16 < 2 ^ ws := by have := bkMaxNodes_le_stateWords tw W; wr_omega
  sep_step -- cnt := orderHeadsP(...)
  subst cnt
  sep_run
  · dsimp only [m]; wr_omega
  · intro _ _ _; exact ⟨htrunk_br, hhead_br, hord_br⟩

/-- 1-loop writer assembling the complete `bkStateWords tw W` output buffer for nonempty `X'`. -/
wram_def bkProjWriteNodes (fillP writeNodeP : ℕ)
    (pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, cnt, pout, praw, ptmp, ptyp) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stride := W + 2 * tw + 6
  mem[pout] := cnt
  for i in 0 .. cnt {
    _r := writeNodeP(pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, i,
      pout + 1 + i * stride, praw, ptmp, ptyp)
    _r := 0
  }
  if cnt < M {
    _r := fillP(pout + 1 + cnt * stride, (M - cnt) * stride, 0)
  }
  return 0
}

noncomputable def bkProjWriteNodesSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × Finset ℕ × Finset ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨tw, W, q, B, X', addCost, trunk, head, heads, hIdx⟩ args =>
    let m := q.1.1
    let R := bkMaxNodes W * (2 * tw + 3)
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ)
      (pout : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, heads.length, pout, praw, ptmp, ptyp] ∧
        ∃ (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card),
          trunk.length = m ∧ head.length = m ∧ hIdx.length = m ∧ (∀ x ∈ head, x ≤ 1) ∧
          (∀ u : Fin m, trunk.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes then 1 else 0) ∧
          (∀ u : Fin m, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) ∧
          heads = (orderedSegHeads (stateTrunkData q hX'_sub hne hq)).map Fin.val ∧
          (∀ u < m, head.getD u 0 = 1 → hIdx.getD u 0 = heads.idxOf u) ∧
          R + bkStateWords tw W + 32 < 2 ^ ws⌝ *
        Assn.list pq (encodeBKState tw W q) * Assn.list psub (subIndicator W B X') *
        Assn.list ptrunk trunk * Assn.list phead head * Assn.list pheads heads * Assn.list pheadIdx hIdx *
        Assn.block pout (bkStateWords tw W) *
        Assn.block praw R * Assn.block ptmp R * Assn.block ptyp (R + 2)
  post := fun ⟨tw, W, q, B, X', addCost, trunk, head, heads, hIdx⟩ args r =>
    let R := bkMaxNodes W * (2 * tw + 3)
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ)
      (pout : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, heads.length, pout, praw, ptmp, ptyp] ∧
        r = 0⌝ *
        Assn.list pq (encodeBKState tw W q) * Assn.list psub (subIndicator W B X') *
        Assn.list ptrunk trunk * Assn.list phead head * Assn.list pheads heads * Assn.list pheadIdx hIdx *
        (⨆ (hX'_sub : X' ⊆ B) (hq : q.IsValid B.card),
          Assn.list pout (encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' hX'_sub hq))) *
        Assn.block praw R * Assn.block ptmp R * Assn.block ptyp (R + 2)

private lemma encodeBKNode_getD_seqLen (tw W : ℕ) (par : Option ℕ) (a : Finset (Fin (W + 1))) (s : List ℕ) :
    (encodeBKNode tw W par a s).getD (W + 2) 0 = s.length := by
  unfold encodeBKNode
  rw [List.getD_eq_getElem _ _ (by simp [List.length_append]; wr_omega),
    List.getElem_append_left (by simp [List.length_append]),
    List.getElem_append_right (by simp)]
  simp

set_option maxHeartbeats 600000 in
theorem bkProjWriteNodes_meets {ws : ℕ} {prog : Program} {f fillP writeNodeP : ℕ}
    {Tfill : ℕ → ℕ} {Twn : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjWriteNodes fillP writeNodeP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hwn : Meets ws prog writeNodeP ((bkProjWriteNodeSpec ws).withCost fun x _ =>
      Twn (x.1.getD 0 0) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1))
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b) :
    Meets ws prog f ((bkProjWriteNodesSpec ws).withCost fun ⟨tw, W, q, _, _, _, _, _, _, _⟩ _ =>
      bkMaxNodes W * (Twn q.1.1 tw W + 40) + Tfill (bkStateWords tw W) + 100) := by
  sep_enter ⟨tw, W, q, B, X', addCost, trunk, head, heads, hIdx⟩ with hpack
  rcases hpack with ⟨hX'_sub, hne, hq, htr_len, hhd_len, hhi_len, hhd01, htrunk_br, hhead_br, hheads_eq, hhIdx_br, hws⟩
  sep_apply (show Assn.block pout (bkStateWords tw W) =
    ⨆ initP : List ℕ, ⌜initP.length = bkStateWords tw W⌝ * Assn.list pout initP from rfl)
  sep_words
  have hpout_end : pout + bkStateWords tw W ≤ 2 ^ ws := by
    have hpos : 0 < initP.length := by rw [h]; unfold bkStateWords; wr_omega
    have := hwords_7 (List.ne_nil_of_length_pos hpos)
    wr_omega
  sep_apply (Assn.list_le_block (a := pout) h)
  generalize hbuf_def : encodeBKState tw W q = buf
  generalize hsub_def : subIndicator W B X' = sub
  wr_set m := q.1.1
  wr_set L := stateTrunkData q hX'_sub hne hq
  wr_set bAdd : Bool := decide (addCost ≠ 0)
  generalize hq'_def : projectCharModel tw W bAdd q B X' hX'_sub hq = q'
  generalize hM0_def : bkMaxNodes W = M0
  generalize hNW_def : bkNodeWords tw W = NW
  generalize hR0_def : M0 * (2 * tw + 3) = R0
  have hR_eq : bkMaxNodes W * (2 * tw + 3) = R0 := by rw [hM0_def, hR0_def]
  rw [hR_eq] at hws
  have hbuf_len : buf.length = bkStateWords tw W := by rw [← hbuf_def]; exact encodeBKState_length tw W q
  have hsub_len : sub.length = W + 1 := by rw [← hsub_def]; exact subIndicator_length W B X'
  have hsub01 : ∀ k < W + 1, sub.getD k 0 ≤ 1 := fun k hk => by
    rw [← hsub_def, subIndicator_getD W B X' hk]; split_ifs <;> wr_omega
  have h0_getD : buf.getD 0 0 = m := by
    rw [← hbuf_def, List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q
  have hmM : m ≤ M0 := by rw [← hM0_def]; exact Nat.lt_succ_iff.mp q.1.2
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hNW_eq : W + 2 * tw + 6 = NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
  have hq'_card : q'.1.1 = L.segHeads.card := by
    rw [← hq'_def]; simp [projectCharModel, hne, L]
  have hcnt_eq : heads.length = q'.1.1 := by
    rw [hheads_eq, List.length_map, orderedSegHeads_length, hq'_card]
  have hcnt_le_M : heads.length ≤ M0 := by rw [hcnt_eq, ← hM0_def]; exact Nat.lt_succ_iff.mp q'.1.2
  have hM_lt : M0 < 2 ^ ws := by rw [← hM0_def]; have := bkMaxNodes_le_stateWords tw W; wr_omega
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_nlinarith
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  -- Node-level validity facts for `q` needed by `bkProjWriteNode`
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
  have hq2 := hq.2; simp only [hB_ne, ↓reduceDIte] at hq2
  have hq_node := hq2.choose_spec.choose_spec.1
  have hseqs_valid : ∀ u < m, buf.getD (1 + u * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 ∧
      ∀ j < buf.getD (1 + u * bkNodeWords tw W + W + 2) 0,
        buf.getD (1 + u * bkNodeWords tw W + W + 3 + j) 0 + (W + 1) < 2 ^ ws := by
    intro u hu
    have huM : u < bkMaxNodes W := by rw [hM0_def]; wr_omega
    have hslen : buf.getD (1 + u * bkNodeWords tw W + W + 2) 0 = (q.2.seq ⟨u, hu⟩).1.length := by
      rw [← hbuf_def, List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) huM; unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W q hu
    have hlen_le : (q.2.seq ⟨u, hu⟩).1.length ≤ 2 * tw + 3 :=
      (mem_bkTypicalSeq_iff.mp (q.2.seq ⟨u, hu⟩).2).2.1
    refine ⟨by wr_omega, fun j hj => ?_⟩
    have hj' : j < (q.2.seq ⟨u, hu⟩).1.length := by wr_omega
    have hval : buf.getD (1 + u * bkNodeWords tw W + W + 3 + j) 0 = (q.2.seq ⟨u, hu⟩).1[j]'hj' := by
      rw [← hbuf_def, List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) huM; unfold bkNodeWords at this ⊢; wr_omega),
        encodeBKState_getElem_seq tw W q hu (by wr_omega), List.getD_eq_getElem _ _ hj']
    have hc_le : (q.2.seq ⟨u, hu⟩).1[j]'hj' ≤ tw + 1 := by
      have := (hq_node ⟨u, hu⟩).2.2 _ (List.getElem_mem hj'); wr_omega
    rw [hval]
    have : W + 2 * tw + 6 < 2 ^ ws := hstride_lt
    wr_omega
  -- Split `Assn.block pout (bkStateWords tw W)` into `[0] * [nodes]`
  sep_apply (show Assn.block pout (bkStateWords tw W) =
    ⨆ x0 : ℕ, (pout ↦ x0) * Assn.block (pout + 1) (M0 * NW) from by
      unfold bkStateWords; rw [hM0_def, hNW_def]
      rw [show 1 + M0 * NW = M0 * NW + 1 by wr_omega, Assn.block_succ])
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hNW_eq] at hstride; subst stride
  sep_step -- mem[pout] := cnt
  generalize henc_def : (fun i : ℕ =>
    if hi : i < q'.1.1 then
      encodeBKNode tw W ((q'.2.parent ⟨i, hi⟩).map Fin.val) (q'.2.alpha ⟨i, hi⟩) (q'.2.seq ⟨i, hi⟩).1
    else zeroBKNode tw W) = encNode
  have henc_apply : ∀ i : ℕ, encNode i =
      if hi : i < q'.1.1 then
        encodeBKNode tw W ((q'.2.parent ⟨i, hi⟩).map Fin.val) (q'.2.alpha ⟨i, hi⟩) (q'.2.seq ⟨i, hi⟩).1
      else zeroBKNode tw W := fun i => congrFun henc_def.symm i
  have henc_len : ∀ k : ℕ, ((List.range k).flatMap encNode).length = k * NW := by
    intro k; induction k with
    | zero => simp
    | succ k' ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      have h1 : (encNode k').length = NW := by
        rw [henc_apply, ← hNW_def]; split_ifs
        · exact encodeBKNode_length _ _ _ _ _
        · simp [zeroBKNode]
      rw [h1]; ring
  sep_for (fun i (r0 : ℕ) =>
    ⟨[pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, heads.length, pout, praw, ptmp, ptyp,
      M0, NW, i, r0],
     i ≤ heads.length,
     (heads.length - i) * (Twn m tw W + 28) + Tfill (bkStateWords tw W) + 30,
     [Assn.list pq buf, Assn.list psub sub, Assn.list ptrunk trunk, Assn.list phead head,
      Assn.list pheads heads, Assn.list pheadIdx hIdx,
      pout ↦ heads.length,
      Assn.list (pout + 1) ((List.range i).flatMap encNode),
      Assn.block (pout + 1 + i * NW) ((M0 - i) * NW),
      Assn.block praw R0, Assn.block ptmp R0, Assn.block ptyp (R0 + 2)]⟩) with r0
  · have hi_q' : i < q'.1.1 := by wr_omega
    have hi_card : i < L.segHeads.card := by wr_omega
    let hFin : {u : Fin m // u ∈ L.segHeads} := (orderedHeadEquiv L).symm ⟨i, hi_card⟩
    have hh_eq : heads.getD i 0 = hFin.1.1 := by
      rw [hheads_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, orderedSegHeads_length]; exact hi_card),
        List.getElem_map]; rfl
    have hh_m : heads.getD i 0 < m := by rw [hh_eq]; exact hFin.1.2
    have ha01 : ∀ k < W + 1, buf.getD (1 + heads.getD i 0 * bkNodeWords tw W + 1 + k) 0 ≤ 1 := by
      intro k hk
      rw [← hbuf_def, List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := heads.getD i 0) (by rw [hM0_def]; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
        encodeBKState_getElem_alpha tw W q hh_m hk]
      split_ifs <;> wr_omega
    have hpar_nz : i ≠ 0 → 1 ≤ buf.getD (1 + heads.getD i 0 * bkNodeWords tw W) 0 ∧
        ValidSegClimb buf head tw W m m (buf.getD (1 + heads.getD i 0 * bkNodeWords tw W) 0 - 1) ∧
        bufSegHeadAux buf head tw W m (buf.getD (1 + heads.getD i 0 * bkNodeWords tw W) 0 - 1) < m ∧
        hIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + heads.getD i 0 * bkNodeWords tw W) 0 - 1)) 0 + 1 < 2 ^ ws := by
      intro hi0
      rw [hh_eq, ← hbuf_def]
      have hh_ne_r : hFin.1 ≠ L.trunkRoot := by
        intro heq
        have h1 : hFin = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := Subtype.ext heq
        have h2 := congrArg (orderedHeadEquiv L) h1
        rw [Equiv.apply_symm_apply, orderedHeadEquiv_root] at h2
        exact hi0 (congrArg Fin.val h2)
      have hhK : hFin.1 ∈ L.trunkNodes := (L.mem_segHeads_iff.mp hFin.2).1
      have hpar_ne := L.parent_ne_none_of_mem_trunkNodes hhK hh_ne_r
      cases hpu : L.T.parent hFin.1 with
      | none => exact absurd hpu hpar_ne
      | some p =>
        have hpK : p ∈ L.trunkNodes := L.parent_mem_trunkNodes hhK hh_ne_r hpu
        have hpar_buf : (encodeBKState tw W q).getD (1 + hFin.1.1 * bkNodeWords tw W) 0 = p.1 + 1 := by
          have hhM_b : hFin.1.1 < bkMaxNodes W := by have := hFin.1.2; rw [← hM0_def] at hmM; wr_omega
          rw [List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hhM_b; unfold bkNodeWords at this ⊢; wr_omega),
            encodeBKState_getElem_par tw W q hFin.1.2]
          change (match L.T.parent hFin.1 with | none => 0 | some x => x.1 + 1) = p.1 + 1
          rw [hpu]
        have hdep_le : L.T.depth p ≤ m := by have := depth_lt_card L.T p; simp at this; wr_omega
        have hseg_eq : bufSegHeadAux (encodeBKState tw W q) head tw W m ((encodeBKState tw W q).getD (1 + hFin.1.1 * bkNodeWords tw W) 0 - 1) = (L.segHead p).1 := by
          rw [hpar_buf, Nat.add_sub_cancel]
          exact bufSegHeadAux_encodeBKState q hX'_sub hne hq hhead_br m p hpK hdep_le
        have hsh_mem : L.segHead p ∈ L.segHeads := (L.segHead_spec hpK).1
        have hsh_h1 : head.getD (L.segHead p).1 0 = 1 := by rw [hhead_br, ite_eq_left hsh_mem]
        have hhi_lt : hIdx.getD (L.segHead p).1 0 < heads.length := by
          rw [hhIdx_br (L.segHead p).1 (L.segHead p).2 hsh_h1, hheads_eq]
          rw [List.idxOf_lt_length_iff, List.mem_map]
          exact ⟨L.segHead p, (mem_orderedSegHeads_iff L _).mpr hsh_mem, rfl⟩
        refine ⟨by wr_omega, ?_, by rw [hseg_eq]; exact (L.segHead p).2, by rw [hseg_eq]; wr_omega⟩
        rw [hpar_buf, Nat.add_sub_cancel]
        exact validSegClimb_encodeBKState q hX'_sub hne hq hhead_br m p hpK hdep_le
    have hwalk : ValidSegWalk buf trunk head tw W m m (heads.getD i 0) := by
      rw [hh_eq, ← hbuf_def]
      exact validSegWalk_encodeBKState q hX'_sub hne hq htrunk_br hhead_br m hFin.1
        (L.mem_segHeads_iff.mp hFin.2).1 (by wr_omega)
    have hwritten : projWrittenNode buf sub trunk head heads hIdx tw W addCost i =
        encodeBKNode tw W ((q'.2.parent ⟨i, hi_q'⟩).map Fin.val) (q'.2.alpha ⟨i, hi_q'⟩) (q'.2.seq ⟨i, hi_q'⟩).1 := by
      rw [← hbuf_def, ← hsub_def]
      subst hq'_def
      exact projWrittenNode_encodeBKState q hX'_sub hne hq addCost htrunk_br hhead_br hheads_eq hhIdx_br hi_q'
    have htseq_le : (typicalSeq (bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m (heads.getD i 0)))).length ≤ 2 * tw + 3 := by
      have hget_eq := congrArg (fun l : List ℕ => l.getD (W + 2) 0) hwritten
      have hl_getD : (projWrittenNode buf sub trunk head heads hIdx tw W addCost i).getD (W + 2) 0 =
          (typicalSeq (bufRawSeq buf sub tw W addCost (bufSegPathList buf trunk head tw W m m (heads.getD i 0)))).length := by
        unfold projWrittenNode
        dsimp only
        rw [h0_getD]
        wr_set p1 := [if i = 0 then 0 else hIdx.getD (bufSegHeadAux buf head tw W m (buf.getD (1 + heads.getD i 0 * bkNodeWords tw W) 0 - 1)) 0 + 1] ++
            projAlphaList buf sub tw W (heads.getD i 0) (W + 1)
        have hp1_len : p1.length = W + 2 := by simp [p1, projAlphaList_length]
        rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [hp1_len]),
          List.getElem_append_right (by wr_omega)]
        simp [hp1_len]
      have hr_getD : (encodeBKNode tw W ((q'.2.parent ⟨i, hi_q'⟩).map Fin.val) (q'.2.alpha ⟨i, hi_q'⟩) (q'.2.seq ⟨i, hi_q'⟩).1).getD (W + 2) 0 =
          (q'.2.seq ⟨i, hi_q'⟩).1.length :=
        encodeBKNode_getD_seqLen tw W _ _ _
      rw [← hl_getD, hget_eq, hr_getD]
      exact (mem_bkTypicalSeq_iff.mp (q'.2.seq ⟨i, hi_q'⟩).2).2.1
    have hsplit_i : Assn.block (pout + 1 + i * NW) ((M0 - i) * NW) =
        Assn.block (pout + 1 + i * NW) (bkNodeWords tw W) *
        Assn.block (pout + 1 + (i + 1) * NW) ((M0 - (i + 1)) * NW) := by
      have hmul : (M0 - i) * NW = NW + (M0 - (i + 1)) * NW := by
        rw [show M0 - i = 1 + (M0 - (i + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
      rw [hmul, Assn.block_add, hNW_def]
      congr 2; rw [Nat.add_mul, Nat.one_mul]; wr_omega
    have hiNW_lt : pout + 1 + i * NW < 2 ^ ws := by
      have h1 : (i + 1) * NW ≤ M0 * NW := Nat.mul_le_mul_right NW (by wr_omega)
      have h2 : 1 + M0 * NW = bkStateWords tw W := by unfold bkStateWords; rw [hM0_def, hNW_def]
      have h3 : 1 ≤ NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hi1_lt : pout + 1 < 2 ^ ws := by wr_omega
    have hiNW_mul : i * NW < 2 ^ ws := by wr_omega
    sep_apply hsplit_i
    sep_apply (show Assn.block praw R0 = Assn.block praw (bkMaxNodes W * (2 * tw + 3)) from by rw [hR_eq])
    sep_apply (show Assn.block ptmp R0 = Assn.block ptmp (bkMaxNodes W * (2 * tw + 3)) from by rw [hR_eq])
    sep_apply (show Assn.block ptyp (R0 + 2) = Assn.block ptyp (bkMaxNodes W * (2 * tw + 3) + 2) from by rw [hR_eq])
    -- match `buf.getD 0 0` in `bkProjWriteNodeSpec`
    have htseq_le' : (typicalSeq (bufRawSeq buf sub tw W addCost
        (bufSegPathList buf trunk head tw W (buf.getD 0 0) (buf.getD 0 0) (heads.getD i 0)))).length ≤ 2 * tw + 3 := by
      rw [h0_getD]; exact htseq_le
    sep_step from (buf, sub, trunk, head, heads, hIdx, tw, W, addCost, i) -- writeNodeP(...)
    have hmerge : Assn.list (pout + 1) ((List.range i).flatMap encNode) *
        Assn.list (pout + 1 + i * NW) (projWrittenNode buf sub trunk head heads hIdx tw W addCost i) =
        Assn.list (pout + 1) ((List.range (i + 1)).flatMap encNode) := by
      rw [hwritten]
      have henc_i : encNode i = encodeBKNode tw W ((q'.2.parent ⟨i, hi_q'⟩).map Fin.val)
          (q'.2.alpha ⟨i, hi_q'⟩) (q'.2.seq ⟨i, hi_q'⟩).1 := by
        rw [henc_apply, dif_pos hi_q']
      rw [← henc_i, show pout + 1 + i * NW = pout + 1 + ((List.range i).flatMap encNode).length by rw [henc_len],
        ← Assn.list_append]
      congr 1
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    sep_apply hmerge
    sep_run -- _r := 0
    rw [h0_getD]; push_cast; wr_linarith
  · -- After loop: zero-fill the tail `(M0 - cnt) * NW` words if `cnt < M0`!
    sep_step -- if cnt < M
    · -- `cnt < M0`: zero-fill the tail
      have htail_le : (M0 - heads.length) * NW ≤ bkStateWords tw W := by
        unfold bkStateWords; rw [hM0_def, hNW_def]
        have : (M0 - heads.length) * NW ≤ M0 * NW := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        wr_omega
      have hcntNW_lt : pout + 1 + heads.length * NW < 2 ^ ws := by
        have h1' : (heads.length + 1) * NW ≤ M0 * NW := Nat.mul_le_mul_right NW (by wr_omega)
        have h2 : 1 + M0 * NW = bkStateWords tw W := by unfold bkStateWords; rw [hM0_def, hNW_def]
        have hNW_pos : 1 ≤ NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
        rw [Nat.add_mul, Nat.one_mul] at h1'; wr_omega
      have hfill_le := hfill_mono _ _ htail_le
      sep_apply (show Assn.block (pout + 1 + heads.length * NW) ((M0 - heads.length) * NW) =
        ⨆ initT : List ℕ, ⌜initT.length = (M0 - heads.length) * NW⌝ *
          Assn.list (pout + 1 + heads.length * NW) initT from rfl)
      sep_step -- fillP(...)
      have hfull_eq : (pout ↦ heads.length) * Assn.list (pout + 1) ((List.range heads.length).flatMap encNode) *
          Assn.list (pout + 1 + heads.length * NW) (List.replicate initT.length 0) =
          Assn.list pout (encodeBKState tw W q') := by
        rw [h_1, hcnt_eq]
        have htail_flat : List.replicate ((M0 - q'.1.1) * NW) 0 =
            ((List.range M0).drop q'.1.1).flatMap encNode := by
          have hdrop : (List.range M0).drop q'.1.1 =
              (List.range (M0 - q'.1.1)).map (· + q'.1.1) := by
            apply List.ext_getElem (by simp)
            intro k hk1 _; simp; wr_omega
          rw [hdrop, List.flatMap_map]
          have hzero : ∀ n : ℕ, ((List.range n).flatMap fun k => encNode (k + q'.1.1)) =
              List.replicate (n * NW) 0 := by
            intro n; induction n with
            | zero => simp
            | succ n' ih =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, ih]
              have hge : ¬ n' + q'.1.1 < q'.1.1 := by wr_omega
              rw [henc_apply, dite_eq_right hge]
              simp only [zeroBKNode, ← hNW_def, ← List.replicate_add]
              congr 1; ring
          exact (hzero (M0 - q'.1.1)).symm
        rw [htail_flat]
        have hmerge1 : Assn.list (pout + 1) ((List.range q'.1.1).flatMap encNode) *
            Assn.list (pout + 1 + q'.1.1 * NW) (((List.range M0).drop q'.1.1).flatMap encNode) =
            Assn.list (pout + 1) ((List.range M0).flatMap encNode) := by
          rw [show pout + 1 + q'.1.1 * NW = pout + 1 + ((List.range q'.1.1).flatMap encNode).length by rw [henc_len],
            ← Assn.list_append, ← List.flatMap_append]
          congr 2
          have htake : List.range q'.1.1 = (List.range M0).take q'.1.1 := by
            apply List.ext_getElem (by simp; wr_omega)
            intro k hk1 _; simp
          rw [htake, List.take_append_drop]
        rw [mul_assoc, hmerge1, ← Assn.list_singleton,
          show pout + 1 = pout + [q'.1.1].length from rfl, ← Assn.list_append, ← henc_def, ← hM0_def]
        rfl
      sep_apply hfull_eq
      sep_apply (show Assn.list pout (encodeBKState tw W q') ≤
          ⨆ (h1 : X' ⊆ B) (h2 : q.IsValid B.card),
            Assn.list pout (encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' h1 h2)) from
        le_iSup_of_le hX'_sub (le_iSup_of_le hq (by rw [hq'_def])))
      sep_apply (show Assn.list pq buf = Assn.list pq (encodeBKState tw W q) from by rw [hbuf_def])
      sep_apply (show Assn.list psub sub = Assn.list psub (subIndicator W B X') from by rw [hsub_def])
      sep_apply (show Assn.block praw R0 = Assn.block praw (bkMaxNodes W * (2 * tw + 3)) from by rw [hR_eq])
      sep_apply (show Assn.block ptmp R0 = Assn.block ptmp (bkMaxNodes W * (2 * tw + 3)) from by rw [hR_eq])
      sep_apply (show Assn.block ptyp (R0 + 2) = Assn.block ptyp (bkMaxNodes W * (2 * tw + 3) + 2) from by rw [hR_eq])
      sep_run -- return 0
      rw [h_1]; zify at hfill_le; wr_linarith
    · -- `cnt = M0`: tail has length 0!
      have hcntM : heads.length = M0 := by wr_omega
      have hfull_eq : (pout ↦ heads.length) * Assn.list (pout + 1) ((List.range heads.length).flatMap encNode) *
          Assn.block (pout + 1 + heads.length * NW) ((M0 - heads.length) * NW) =
          Assn.list pout (encodeBKState tw W q') := by
        rw [show M0 - heads.length = 0 by wr_omega, Nat.zero_mul, Assn.block_zero, mul_one,
          ← Assn.list_singleton, show pout + 1 = pout + [heads.length].length from rfl, ← Assn.list_append]
        congr 1
        conv_lhs => arg 1; rw [hcnt_eq]
        conv_lhs => arg 2; arg 2; rw [hcntM, ← hM0_def]
        rw [← henc_def]; rfl
      sep_apply hfull_eq
      sep_apply (show Assn.list pout (encodeBKState tw W q') ≤
          ⨆ (h1 : X' ⊆ B) (h2 : q.IsValid B.card),
            Assn.list pout (encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' h1 h2)) from
        le_iSup_of_le hX'_sub (le_iSup_of_le hq (by rw [hq'_def])))
      sep_apply (show Assn.list pq buf = Assn.list pq (encodeBKState tw W q) from by rw [hbuf_def])
      sep_apply (show Assn.list psub sub = Assn.list psub (subIndicator W B X') from by rw [hsub_def])
      sep_apply (show Assn.block praw R0 = Assn.block praw (bkMaxNodes W * (2 * tw + 3)) from by rw [hR_eq])
      sep_apply (show Assn.block ptmp R0 = Assn.block ptmp (bkMaxNodes W * (2 * tw + 3)) from by rw [hR_eq])
      sep_apply (show Assn.block ptyp (R0 + 2) = Assn.block ptyp (bkMaxNodes W * (2 * tw + 3) + 2) from by rw [hR_eq])
      sep_run -- skip; return 0
  · simp only [List.range_zero, List.flatMap_nil, Assn.list_nil, Nat.zero_mul, Nat.add_zero,
      Nat.sub_zero, one_mul]
    have hmul : heads.length * (Twn m tw W + 37) ≤ M0 * (Twn m tw W + 40) :=
      Nat.mul_le_mul hcnt_le_M (by wr_omega)
    rw [mul_comm (Assn.block (pout + 1) (M0 * NW))]
    refine Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl
    zify at hmul; push_cast; wr_linarith

/-- Scratch-space size (in words) required by `bkProject`. -/
def bkProjScratchWords (tw W : ℕ) : ℕ :=
  let M := bkMaxNodes W
  let R := M * (2 * tw + 3)
  M * M + 6 * M + 3 * R + 2

/-- Full deterministic Word-RAM trunk projection procedure (`[Dyn2023, Lemma A.3]`):
writes `encodeBKState tw W (projectCharModel tw W (addCost ≠ 0) q B X' hX'_sub hq)` into `pout`
using a single contiguous scratch buffer `pscr` of `bkProjScratchWords tw W` words. -/
wram_def bkProject (fillP subCardP markAllP writeNodesP : ℕ)
    (pq, tw, W, addCost, psub, pout, pscr) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stride := W + 2 * tw + 6
  bX := subCardP(psub, W)
  if bX == 0 {
    _r := fillP(pout, 1 + M * stride, 0)
    return 0
  }
  R := M * (2 * tw + 3)
  panc := pscr
  pterm := panc + M * M
  ptrunk := pterm + M
  pcrit := ptrunk + M
  phead := pcrit + M
  pheads := phead + M
  pheadIdx := pheads + M
  praw := pheadIdx + M
  ptmp := praw + R
  ptyp := ptmp + R
  cnt := markAllP(pq, tw, W, psub, panc, pterm, ptrunk, pcrit, phead, pheads, pheadIdx)
  _r := writeNodesP(pq, tw, W, addCost, psub, ptrunk, phead, pheads, pheadIdx, cnt, pout, praw, ptmp, ptyp)
  return 0
}

noncomputable def bkProjectSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun ⟨tw, W, q, B, X', addCost⟩ args =>
    ⨆ (pq : ℕ) (psub : ℕ) (pout : ℕ) (pscr : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, pout, pscr] ∧
        X' ⊆ B ∧ q.IsValid B.card ∧
        bkStateWords tw W + bkProjScratchWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pq (encodeBKState tw W q) * Assn.list psub (subIndicator W B X') *
        Assn.block pout (bkStateWords tw W) * Assn.block pscr (bkProjScratchWords tw W)
  post := fun ⟨tw, W, q, B, X', addCost⟩ args r =>
    ⨆ (pq : ℕ) (psub : ℕ) (pout : ℕ) (pscr : ℕ),
      ⌜args = [pq, tw, W, addCost, psub, pout, pscr] ∧ r = 0⌝ *
        Assn.list pq (encodeBKState tw W q) * Assn.list psub (subIndicator W B X') *
        (⨆ (hX'_sub : X' ⊆ B) (hq : q.IsValid B.card),
          Assn.list pout (encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' hX'_sub hq))) *
        Assn.block pscr (bkProjScratchWords tw W)

set_option maxHeartbeats 600000 in
theorem bkProject_meets {ws : ℕ} {prog : Program} {f fillP subCardP markAllP writeNodesP : ℕ}
    {Tfill Tsc : ℕ → ℕ} {Tma Twn : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProject fillP subCardP markAllP writeNodesP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hsc : Meets ws prog subCardP ((bkProjSubCardSpec ws).withCost fun x _ => Tsc x.2))
    (hma : Meets ws prog markAllP ((bkProjMarkAllSpec ws).withCost fun x _ => Tma x.2.2.1.1.1 x.2.1))
    (hwn : Meets ws prog writeNodesP ((bkProjWriteNodesSpec ws).withCost fun x _ => Twn x.1 x.2.1))
    (hma_mono : ∀ m1 m2 W, m1 ≤ m2 → Tma m1 W ≤ Tma m2 W) :
    Meets ws prog f ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
      Tsc W + Tfill (bkStateWords tw W) + Tma (bkMaxNodes W) W + Twn tw W + 160) := by
  sep_enter ⟨tw, W, q, B, X', addCost⟩ with hX'_sub hq hws
  sep_apply (show Assn.block pscr (bkProjScratchWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkProjScratchWords tw W⌝ * Assn.list pscr initS from rfl)
  sep_words
  have hscr_end : pscr + bkProjScratchWords tw W ≤ 2 ^ ws := by
    have hpos : 0 < initS.length := by rw [h]; unfold bkProjScratchWords; dsimp only; wr_omega
    have := hwords_3 (List.ne_nil_of_length_pos hpos)
    wr_omega
  sep_apply (Assn.list_le_block (a := pscr) h)
  generalize hM0_def : bkMaxNodes W = M0
  generalize hR0_def : M0 * (2 * tw + 3) = R0
  wr_set m := q.1.1
  have hmM : m ≤ M0 := by rw [← hM0_def]; exact Nat.lt_succ_iff.mp q.1.2
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hM_le_scr : M0 ≤ bkProjScratchWords tw W := by
    unfold bkProjScratchWords; dsimp only; rw [hM0_def]; wr_omega
  have hM2_le_scr : M0 * M0 ≤ bkProjScratchWords tw W := by
    unfold bkProjScratchWords; dsimp only; rw [hM0_def]; wr_omega
  have hR_le_scr : R0 ≤ bkProjScratchWords tw W := by
    unfold bkProjScratchWords; dsimp only; rw [hM0_def, hR0_def]; wr_omega
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_nlinarith
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hsub_len : (subIndicator W B X').length = W + 1 := subIndicator_length W B X'
  have hsub_sum : (subIndicator W B X').sum = X'.card := subIndicator_sum hq.1 hX'_sub
  have hX'_le : X'.card ≤ W + 1 := le_trans (Finset.card_le_card hX'_sub) hq.1
  have hst_eq : 1 + M0 * (W + 2 * tw + 6) = bkStateWords tw W := by
    rw [← hM0_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hst_lt : 1 + M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; subst hstride
  sep_step -- bX := subCardP(...)
  sep_step -- if bX == 0
  · -- `X' = ∅`: zero-fill `pout`!
    have hX'_empty : ¬ X'.Nonempty := by
      intro hne; have := Finset.card_pos.mpr hne; wr_omega
    sep_apply (show Assn.block pout (bkStateWords tw W) =
      ⨆ initO : List ℕ, ⌜initO.length = bkStateWords tw W⌝ * Assn.list pout initO from rfl)
    sep_step -- seq_assoc
    have hinit_len : 1 + M0 * (W + 2 * tw + 6) = initO.length := by rw [h_1, hst_eq]
    sep_step -- fillP(...)
    have hrep_eq : List.replicate initO.length 0 =
        encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' hX'_sub hq) := by
      rw [h_1, projectCharModel, dite_eq_right hX'_empty, encodeBKState_empty]
    rw [hrep_eq]
    sep_apply (show Assn.list pout (encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' hX'_sub hq)) ≤
        ⨆ (h1 : X' ⊆ B) (h2 : q.IsValid B.card),
          Assn.list pout (encodeBKState tw W (projectCharModel tw W (decide (addCost ≠ 0)) q B X' h1 h2)) from
      le_iSup_of_le hX'_sub (le_iSup_of_le hq le_rfl))
    sep_run
    rw [h_1]; wr_omega
  · -- `X'.Nonempty`
    have hne : X'.Nonempty := Finset.card_pos.mp (by wr_omega)
    have hma_le := hma_mono m (bkMaxNodes W) W (by rw [hM0_def]; exact hmM)
    have hR0_eq : R0 = bkMaxNodes W * (2 * tw + 3) := by rw [← hR0_def, ← hM0_def]
    have hscr_sum : bkProjScratchWords tw W = M0 * M0 + 6 * M0 + 3 * R0 + 2 := by
      unfold bkProjScratchWords; dsimp only; rw [hM0_def, hR0_def]
    sep_step -- skip
    sep_step; rw [hR0_def] at hR; subst R
    sep_step -- panc := pscr
    sep_step -- pterm := pscr + M0 * M0
    sep_step -- ptrunk := pterm + M0
    sep_step -- pcrit := ptrunk + M0
    sep_step -- phead := pcrit + M0
    sep_step -- pheads := phead + M0
    sep_step -- pheadIdx := pheads + M0
    sep_step -- praw := pheadIdx + M0
    sep_step -- ptmp := praw + R0
    sep_step -- ptyp := ptmp + R0
    -- Split `Assn.block pscr (bkProjScratchWords tw W)` matching the exact register expressions!
    have hsplit_scr : Assn.block pscr (bkProjScratchWords tw W) =
        Assn.block pscr (m * m) * Assn.block (pscr + m * m) (M0 * M0 - m * m) *
        Assn.block pterm m * Assn.block (pterm + m) (M0 - m) *
        Assn.block (pterm + M0) m * Assn.block (pterm + M0 + m) (M0 - m) *
        Assn.block pcrit m * Assn.block (pcrit + m) (M0 - m) *
        Assn.block (pcrit + M0) m * Assn.block (pcrit + M0 + m) (M0 - m) *
        Assn.block pheads m * Assn.block (pheads + m) (M0 - m) *
        Assn.block (pheads + M0) m * Assn.block (pheads + M0 + m) (M0 - m) *
        Assn.block praw (bkMaxNodes W * (2 * tw + 3)) *
        Assn.block (praw + R0) (bkMaxNodes W * (2 * tw + 3)) *
        Assn.block ptyp (bkMaxNodes W * (2 * tw + 3) + 2) := by
      have hm2 : m * m ≤ M0 * M0 := Nat.mul_le_mul hmM hmM
      have htot : bkProjScratchWords tw W =
          M0 * M0 + (M0 + (M0 + (M0 + (M0 + (M0 + (M0 + (R0 + (R0 + (R0 + 2))))))))) := by
        unfold bkProjScratchWords; dsimp only; rw [hM0_def, hR0_def]; wr_omega
      rw [htot]
      repeat rw [Assn.block_add]
      rw [← hpterm, ← hpcrit, ← hpheads, ← hpraw, ← hptyp, ← hR0_eq]
      have hsp : ∀ p : ℕ, Assn.block p M0 = Assn.block p m * Assn.block (p + m) (M0 - m) := fun p => by
        conv_lhs => rw [show M0 = m + (M0 - m) by wr_omega, Assn.block_add]
      have hsp2 : Assn.block pscr (M0 * M0) = Assn.block pscr (m * m) * Assn.block (pscr + m * m) (M0 * M0 - m * m) := by
        conv_lhs => rw [show M0 * M0 = m * m + (M0 * M0 - m * m) by wr_omega, Assn.block_add]
      rw [hsp2, hsp, hsp, hsp, hsp, hsp, hsp]
      ac_rfl
    have hM2_ws : bkStateWords tw W + bkMaxNodes W * bkMaxNodes W + 16 < 2 ^ ws := by
      rw [hM0_def]; wr_omega
    sep_apply hsplit_scr
    sep_step from ⟨tw, W, q, B, X'⟩ -- cnt := markAllP(...)
      with hanc_len hterm_len htr_len hcr_len hhd_len hhi_len hhIdx_br hhd01 hbr_all hcnt_le_m
    obtain ⟨htrunk_br, hhead_br, hheads_eq⟩ := hbr_all hX'_sub hne hq
    have hR0_ws : bkMaxNodes W * (2 * tw + 3) + bkStateWords tw W + 32 < 2 ^ ws := by
      rw [hM0_def, hR0_def]; wr_omega
    have hpack_wn : ∃ (hX'_sub : X' ⊆ B) (hne : X'.Nonempty) (hq : q.IsValid B.card),
        trunk.length = q.1.1 ∧ head.length = q.1.1 ∧ hIdx.length = q.1.1 ∧ (∀ x ∈ head, x ≤ 1) ∧
        (∀ u : Fin q.1.1, trunk.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).trunkNodes then 1 else 0) ∧
        (∀ u : Fin q.1.1, head.getD u.1 0 = if u ∈ (stateTrunkData q hX'_sub hne hq).segHeads then 1 else 0) ∧
        heads = (orderedSegHeads (stateTrunkData q hX'_sub hne hq)).map Fin.val ∧
        (∀ u < q.1.1, head.getD u 0 = 1 → hIdx.getD u 0 = heads.idxOf u) ∧
        bkMaxNodes W * (2 * tw + 3) + bkStateWords tw W + 32 < 2 ^ ws :=
      ⟨hX'_sub, hne, hq, htr_len, hhd_len, hhi_len, hhd01, htrunk_br, hhead_br, hheads_eq, hhIdx_br, hR0_ws⟩
    sep_step from ⟨tw, W, q, B, X', addCost, trunk, head, heads, hIdx⟩ -- writeNodesP(...)
    -- Reassemble all 10 scratch blocks back into `Assn.block pscr (bkProjScratchWords tw W)`!
    have hm2 : m * m ≤ M0 * M0 := Nat.mul_le_mul hmM hmM
    sep_apply (list_block_le_block (m := m * m) (cap := M0 * M0) hanc_len hm2)
    sep_apply (list_block_le_block (m := m) (cap := M0) hterm_len hmM)
    sep_apply (list_block_le_block (m := m) (cap := M0) htr_len hmM)
    sep_apply (list_block_le_block (m := m) (cap := M0) hcr_len hmM)
    sep_apply (list_block_le_block (m := m) (cap := M0) hhd_len hmM)
    sep_apply (list_block_le_block (m := heads.length) (cap := m) rfl hcnt_le_m)
    sep_apply (block_merge_le (p := pheads) (m := m) (cap := M0) hmM)
    sep_apply (list_block_le_block (m := m) (cap := M0) hhi_len hmM)
    have hremerge :
        Assn.block pscr (M0 * M0) *
        Assn.block pterm M0 *
        Assn.block (pterm + M0) M0 *
        Assn.block pcrit M0 *
        Assn.block (pcrit + M0) M0 *
        Assn.block pheads M0 *
        Assn.block (pheads + M0) M0 *
        Assn.block praw (bkMaxNodes W * (2 * tw + 3)) *
        Assn.block (praw + R0) (bkMaxNodes W * (2 * tw + 3)) *
        Assn.block ptyp (bkMaxNodes W * (2 * tw + 3) + 2) =
        Assn.block pscr (bkProjScratchWords tw W) := by
      have htot : bkProjScratchWords tw W =
          M0 * M0 + (M0 + (M0 + (M0 + (M0 + (M0 + (M0 + (R0 + (R0 + (R0 + 2))))))))) := by
        unfold bkProjScratchWords; dsimp only; rw [hM0_def, hR0_def]; wr_omega
      rw [htot]; repeat rw [Assn.block_add]
      rw [← hpterm, ← hpcrit, ← hpheads, ← hpraw, ← hptyp, ← hR0_eq]
      ac_rfl
    sep_apply hremerge
    sep_run
    rw [hM0_def] at hma_le; dsimp only [m] at hma_le; zify at hma_le; push_cast; wr_linarith

/-- Composed deterministic `WordRAM` module for `bkProject` (depends on `arrayMod`, `typSeqMod`,
`bkCoreMod`). -/
def bkProjectMod : Module String :=
  ⟨[
    ("bkProjSubCard", fun _ => bkProjSubCard),
    ("bkProjIsTerm", fun _ => bkProjIsTerm),
    ("bkProjMarkTerms", fun i => bkProjMarkTerms (i "bkProjIsTerm")),
    ("bkProjIsCommonAnc", fun _ => bkProjIsCommonAnc),
    ("bkProjAncCount", fun _ => bkProjAncCount),
    ("bkProjTrunkRoot", fun i => bkProjTrunkRoot (i "bkProjIsCommonAnc") (i "bkProjAncCount")),
    ("bkProjIsTrunk", fun _ => bkProjIsTrunk),
    ("bkProjMarkTrunk", fun i => bkProjMarkTrunk (i "bkProjIsTrunk")),
    ("bkProjTrunkDeg", fun _ => bkProjTrunkDeg),
    ("bkProjMarkCrit", fun i => bkProjMarkCrit (i "bkProjTrunkDeg")),
    ("bkProjAlphaSubEq", fun _ => bkProjAlphaSubEq),
    ("bkProjMarkHeads", fun i => bkProjMarkHeads (i "bkProjAlphaSubEq")),
    ("bkProjOrderHeads", fun _ => bkProjOrderHeads),
    ("bkProjSegHead", fun _ => bkProjSegHead),
    ("bkProjNextInSeg", fun _ => bkProjNextInSeg),
    ("bkProjWriteAlpha", fun i => bkProjWriteAlpha (i "fill")),
    ("bkProjNodeDelta", fun _ => bkProjNodeDelta),
    ("bkProjAppendShifted", fun _ => bkProjAppendShifted),
    ("bkProjBuildRaw", fun i => bkProjBuildRaw (i "bkProjNextInSeg") (i "bkProjNodeDelta") (i "bkProjAppendShifted")),
    ("bkProjNodePar", fun i => bkProjNodePar (i "bkProjSegHead")),
    ("bkProjWriteNode", fun i => bkProjWriteNode (i "fill") (i "bkProjNodePar") (i "bkProjWriteAlpha")
      (i "bkProjBuildRaw") (i "typSeq") (i "copySlice")),
    ("bkProjMarkAll", fun i => bkProjMarkAll (i "bkAncMat") (i "bkProjMarkTerms") (i "bkProjTrunkRoot")
      (i "bkProjMarkTrunk") (i "bkProjMarkCrit") (i "bkProjMarkHeads") (i "bkProjOrderHeads")),
    ("bkProjWriteNodes", fun i => bkProjWriteNodes (i "fill") (i "bkProjWriteNode")),
    ("bkProject", fun i => bkProject (i "fill") (i "bkProjSubCard") (i "bkProjMarkAll") (i "bkProjWriteNodes"))
  ]⟩

theorem bkProjectMod_noRand : bkProjectMod.NoRand := by
  wram_no_rand

end WramBKProjectAssembly

end MinorDecomp.Dyn
