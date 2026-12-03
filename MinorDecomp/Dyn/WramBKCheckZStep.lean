module

public import MinorDecomp.Dyn.WramBKTransBase

/-!
# Word-RAM Single-Candidate Step (`bkCheckZStep`) for `bkCheckZ`

Implements and verifies `bkCheckZStep` (`bkCheckZStep_meets`), testing
whether the current buffer `bufZ` encodes a valid `BKState` joining `qY` on `qB`'s trunk whose
projection is `≤` some element of `S2` (`[Dyn2023, Lemma A.3]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKCheckZStep

/-- Single-candidate tester inside `bkCheckZ`: returns `1` iff `bufZ` encodes a valid `qZ`
joining `qY` on `qB`'s trunk with `∃ q₂ ∈ S2, BKCharLe q₂ (projectChar false qZ B Z)`. -/
wram_def bkCheckZStep (validWrapP joinWrapP projP hasLeP : ℕ)
    (pqB, pqY, pqZ, tw, W, b, psubZ, pS2, len2, pqProj, pwork) {
  ok := validWrapP(pqZ, tw, W, b, pwork)
  if ok == 1 {
    ok := joinWrapP(pqY, pqZ, pqB, tw, W, pwork)
    if ok == 1 {
      _r := projP(pqZ, tw, W, 0, psubZ, pqProj, pwork)
      ok := hasLeP(pS2, len2, pqProj, tw, W, pwork)
      if ok == 1 { return 1 }
    }
  }
  return 0
}

/-- Predicate tested by `bkCheckZStep` on buffer `bufZ`. -/
def BufCheckZHit {tw W : ℕ} (qB qY : BKState tw W) (B Z : Finset ℕ) (S2 : Finset (BKState tw W))
    (hZ : Z ⊆ B) (bufZ : List ℕ) : Prop :=
  ∃ (qZ : BKState tw W) (hqZ : qZ.IsValid B.card),
    bufZ = encodeBKState tw W qZ ∧
    BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W ∧
    ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false qZ B Z hZ hqZ)

noncomputable def bkCheckZStepSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × BKState tw W × List ℕ × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qB, qY, bufZ, B, Z, qs2, S2⟩ args =>
    ⨆ (pqB : ℕ) (pqY : ℕ) (pqZ : ℕ) (psubZ : ℕ) (pS2 : ℕ) (pqProj : ℕ) (pwork : ℕ),
      ⌜args = [pqB, pqY, pqZ, tw, W, B.card, psubZ, pS2, qs2.length, pqProj, pwork] ∧
        Z ⊆ B ∧ qB.IsValid B.card ∧ qY.IsValid B.card ∧ BKStateSetRep qs2 S2 ∧
        BufZeroTail bufZ tw W ∧ bufZ.getD 0 0 ≤ bkMaxNodes W ∧
        bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list pqY (encodeBKState tw W qY) *
        Assn.list pqZ bufZ *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pqProj (bkStateWords tw W) *
        Assn.block pwork (bkWorkScrWords tw W)
  post := fun ⟨tw, W, qB, qY, bufZ, B, Z, qs2, S2⟩ args r =>
    ⨆ (pqB : ℕ) (pqY : ℕ) (pqZ : ℕ) (psubZ : ℕ) (pS2 : ℕ) (pqProj : ℕ) (pwork : ℕ),
      ⌜args = [pqB, pqY, pqZ, tw, W, B.card, psubZ, pS2, qs2.length, pqProj, pwork] ∧
        ∀ hZ : Z ⊆ B, r = if BufCheckZHit qB qY B Z S2 hZ bufZ then 1 else 0⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list pqY (encodeBKState tw W qY) *
        Assn.list pqZ bufZ *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pqProj (bkStateWords tw W) *
        Assn.block pwork (bkWorkScrWords tw W)

set_option maxHeartbeats 800000 in
theorem bkCheckZStep_meets {ws : ℕ} {prog : Program}
    {f validWrapP joinWrapP projP hasLeP : ℕ}
    {Tv : ℕ → ℕ → ℕ → ℕ} {Tj : ℕ → ℕ → ℕ} {Tpr : ℕ → ℕ → ℕ} {Tle : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckZStep validWrapP joinWrapP projP hasLeP))
    (hv : Meets ws prog validWrapP ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ => Tv tw W b))
    (hj : Meets ws prog joinWrapP ((bkJoinSameWrapSpec ws).withCost fun (_, _, _, tw, W) _ => Tj tw W))
    (hpr : Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ => Tpr tw W))
    (hle : Meets ws prog hasLeP ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ => Tle tw W qs.length)) :
    Meets ws prog f ((bkCheckZStepSpec ws).withCost fun ⟨tw, W, _, _, _, B, _, qs2, _⟩ _ =>
      Tv tw W B.card + Tj tw W + Tpr tw W + Tle tw W qs2.length + 80) := by
  sep_enter ⟨tw, W, qB, qY, bufZ, B, Z, qs2, S2⟩ with hZ hqB hqY hrep2 hzt hm_le hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_join := encodeBKState_join_preconds hqB
  have hY_join := encodeBKState_join_preconds hqY
  have hB_len : (encodeBKState tw W qB).length = bkStateWords tw W := encodeBKState_length tw W qB
  have hY_len : (encodeBKState tw W qY).length = bkStateWords tw W := encodeBKState_length tw W qY
  have hBm_le : (encodeBKState tw W qB).getD 0 0 ≤ bkMaxNodes W := by
    rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qB.1.2
  have hYm_le : (encodeBKState tw W qY).getD 0 0 ≤ bkMaxNodes W := by
    rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qY.1.2
  have hB_j2 := hB_join.2
  have hY_j2 := hY_join.2
  have hB_j1 := hB_join.1
  have hY_j1 := hY_join.1
  have hB_j2a : ∀ i < (encodeBKState tw W qB).getD 0 0,
      (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 :=
    fun i hi => (hB_j2 i hi).1
  have hB_j2b : ∀ i < (encodeBKState tw W qB).getD 0 0,
      ∀ j < (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 2) 0,
        (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1 :=
    fun i hi => (hB_j2 i hi).2
  have hY_j2a : ∀ i < (encodeBKState tw W qY).getD 0 0,
      (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 :=
    fun i hi => (hY_j2 i hi).1
  have hY_j2b : ∀ i < (encodeBKState tw W qY).getD 0 0,
      ∀ j < (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 2) 0,
        (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1 :=
    fun i hi => (hY_j2 i hi).2
  have hpr_le_wk : bkProjScratchWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hch_le_wk : bkCharScrWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hws_pr : bkStateWords tw W + bkProjScratchWords tw W + 64 < 2 ^ ws := by wr_omega
  have hws_le : bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws := by wr_omega
  have hbuf_len : bufZ.length = bkStateWords tw W := hzt.1
  sep_step -- ok := validWrapP
  sep_step -- if ok == 1
  · have hval_ok : BufValid bufZ tw W B.card := by
      by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
    obtain ⟨qZ, hqZ_eq, hqZ_val⟩ := (bufValid_iff_exists_encodeBKState hzt).mp hval_ok
    have hZ_len : (encodeBKState tw W qZ).length = bkStateWords tw W := encodeBKState_length tw W qZ
    have hZm_le : (encodeBKState tw W qZ).getD 0 0 ≤ bkMaxNodes W := by
      rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qZ.1.2
    have hZ_join := encodeBKState_join_preconds hqZ_val
    have hZ_j1 := hZ_join.1
    have hZ_j2 := hZ_join.2
    have hZ_j2a : ∀ i < (encodeBKState tw W qZ).getD 0 0,
        (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 :=
      fun i hi => (hZ_j2 i hi).1
    have hZ_j2b : ∀ i < (encodeBKState tw W qZ).getD 0 0,
        ∀ j < (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 2) 0,
          (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1 :=
      fun i hi => (hZ_j2 i hi).2
    sep_apply (congrArg (Assn.list pqZ) hqZ_eq)
    sep_step -- seq_assoc
    sep_step -- ok := joinWrapP
    sep_step -- if ok == 1
    · have hjs_ok : BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W := by
        by_contra hno; rw [ite_eq_right hno] at hok_1; wr_omega
      sep_apply (block_prefix_split pwork (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk)
      sep_step -- seq_assoc
      sep_step from ⟨tw, W, qZ, B, Z, 0⟩ -- projP
      sep_apply (block_prefix_split pwork (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk).symm
      generalize hqP_def : projectCharModel tw W (decide (0 ≠ 0)) qZ B Z hZ hqZ_val = qP
      have hqP_eq : qP = projectCharModel tw W false qZ B Z hZ hqZ_val := by rw [← hqP_def]; rfl
      sep_apply (block_prefix_split pwork (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk)
      sep_step -- seq_assoc
      sep_step from ⟨tw, W, qs2, qP⟩ -- hasLeP
      sep_apply (block_prefix_split pwork (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk).symm
      sep_apply (Assn.list_le_block (a := pqProj) (encodeBKState_length tw W qP))
      sep_apply (congrArg (Assn.list pqZ) hqZ_eq.symm)
      sep_step -- if ok == 1
      · have hle_buf : ∃ q ∈ qs2, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qP) tw W 1 := by
          by_contra hno; rw [ite_eq_right hno] at hok_2; wr_omega
        have hle_S2 : ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false qZ B Z hZ hqZ_val) := by
          rcases hle_buf with ⟨q, hq_mem, hrel⟩
          rw [hqP_eq] at hrel
          have hle_m := (bufCharRel_encodeBKState_le_iff q _).mp hrel
          have hiso := projectCharModel_iso tw W false qZ B Z hZ hqZ_val
          exact (bkStateSetRep_le_iff hrep2).mp ⟨q, hq_mem, (bkCharIso_bkCharLe_iff (bkCharIso_refl q) hiso).mp hle_m⟩
        have hhit : ∀ hZ' : Z ⊆ B, BufCheckZHit qB qY B Z S2 hZ' bufZ := fun _ =>
          ⟨qZ, hqZ_val, hqZ_eq, hjs_ok, hle_S2⟩
        have hret1 : ∀ hZ' : Z ⊆ B, 1 = if BufCheckZHit qB qY B Z S2 hZ' bufZ then 1 else 0 :=
          fun hZ' => (ite_eq_left (hhit hZ')).symm
        sep_step -- return 1
      · have hnot_le : ¬ ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false qZ B Z hZ hqZ_val) := by
          intro hle_S2
          obtain ⟨q, hq_mem, hle_c⟩ := (bkStateSetRep_le_iff hrep2).mpr hle_S2
          have hiso := projectCharModel_iso tw W false qZ B Z hZ hqZ_val
          have hle_m := (bkCharIso_bkCharLe_iff (bkCharIso_refl q) (bkCharIso_symm hiso)).mp hle_c
          have hrel : ∃ q ∈ qs2, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qP) tw W 1 := by
            refine ⟨q, hq_mem, ?_⟩; rw [hqP_eq]; exact (bufCharRel_encodeBKState_le_iff q _).mpr hle_m
          rw [ite_eq_left hrel] at hok_2; wr_omega
        have hmiss : ∀ hZ' : Z ⊆ B, ¬ BufCheckZHit qB qY B Z S2 hZ' bufZ := by
          rintro _ ⟨qZ', hqZ', heq', _, hle'⟩
          have hqeq : qZ = qZ' := encodeBKState_injective tw W (hqZ_eq.symm.trans heq')
          subst hqeq; exact hnot_le hle'
        have hret0 : ∀ hZ' : Z ⊆ B, 0 = if BufCheckZHit qB qY B Z S2 hZ' bufZ then 1 else 0 :=
          fun hZ' => (ite_eq_right (hmiss hZ')).symm
        sep_step -- skip
        sep_step -- return 0
    · have hnot_js : ¬ BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W := by
        intro hjs; rw [ite_eq_left hjs] at hok_1; wr_omega
      have hmiss : ∀ hZ' : Z ⊆ B, ¬ BufCheckZHit qB qY B Z S2 hZ' bufZ := by
        rintro _ ⟨qZ', _, heq', hjs', _⟩
        have hqeq : qZ = qZ' := encodeBKState_injective tw W (hqZ_eq.symm.trans heq')
        subst hqeq; exact hnot_js hjs'
      have hret0 : ∀ hZ' : Z ⊆ B, 0 = if BufCheckZHit qB qY B Z S2 hZ' bufZ then 1 else 0 :=
        fun hZ' => (ite_eq_right (hmiss hZ')).symm
      sep_apply (congrArg (Assn.list pqZ) hqZ_eq.symm)
      sep_step -- skip
      sep_step -- return 0
  · have hnot_val : ¬ BufValid bufZ tw W B.card := by
      intro hv'; rw [ite_eq_left hv'] at hok; wr_omega
    have hmiss : ∀ hZ' : Z ⊆ B, ¬ BufCheckZHit qB qY B Z S2 hZ' bufZ := by
      rintro _ ⟨qZ', hqZ', heq', _, _⟩
      exact hnot_val ((bufValid_iff_exists_encodeBKState hzt).mpr ⟨qZ', heq', hqZ'⟩)
    have hret0 : ∀ hZ' : Z ⊆ B, 0 = if BufCheckZHit qB qY B Z S2 hZ' bufZ then 1 else 0 :=
      fun hZ' => (ite_eq_right (hmiss hZ')).symm
    sep_step -- skip
    sep_step -- return 0

end BKCheckZStep

end MinorDecomp.Dyn
