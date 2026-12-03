module

public import MinorDecomp.Dyn.WramBKCheckZ

/-!
# Word-RAM Single-Candidate Step (`bkCheckYZStep`) for `bkCheckYZ`

Implements and verifies `bkCheckYZStep` (`bkCheckYZStep_meets`), testing whether the current
buffer `bufY` encodes a valid `BKState` whose projection is `≤` some element of `S1` and admits
a matching `qZ` via `checkZP` (`[Dyn2023, Lemma A.3]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKCheckYZStep

/-- Single-candidate tester inside `bkCheckYZ`: returns `1` iff `bufY` encodes a valid `qY`
with `∃ q₁ ∈ S1, BKCharLe q₁ (projectChar false qY B Y)` and `BKHasJoinZ B Z S2 hZ qB qY`. -/
wram_def bkCheckYZStep (validWrapP projP hasLeP checkZP : ℕ)
    (pqB, pqY, tw, W, b, psubY, psubZ, pS1, len1, pS2, len2, pscrZ) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  pqProj := pscrZ
  pwork := pqProj + stW
  ok := validWrapP(pqY, tw, W, b, pwork)
  if ok == 1 {
    _r := projP(pqY, tw, W, 0, psubY, pqProj, pwork)
    ok := hasLeP(pS1, len1, pqProj, tw, W, pwork)
    if ok == 1 {
      ok := checkZP(pqB, pqY, tw, W, b, psubZ, pS2, len2, pscrZ)
      if ok == 1 { return 1 }
    }
  }
  return 0
}

/-- Predicate tested by `bkCheckYZStep` on buffer `bufY`. -/
def BufCheckYZHit {tw W : ℕ} (qB : BKState tw W) (B Y Z : Finset ℕ)
    (S1 S2 : Finset (BKState tw W)) (hY : Y ⊆ B) (hZ : Z ⊆ B) (bufY : List ℕ) : Prop :=
  ∃ (qY : BKState tw W) (hqY : qY.IsValid B.card),
    bufY = encodeBKState tw W qY ∧
    (∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qY B Y hY hqY)) ∧
    BKHasJoinZ B Z S2 hZ qB qY

noncomputable def bkCheckYZStepSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × List ℕ × Finset ℕ × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qB, bufY, B, Y, Z, qs1, S1, qs2, S2⟩ args =>
    ⨆ (pqB : ℕ) (pqY : ℕ) (psubY : ℕ) (psubZ : ℕ) (pS1 : ℕ) (pS2 : ℕ) (pscrZ : ℕ),
      ⌜args = [pqB, pqY, tw, W, B.card, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrZ] ∧
        Y ⊆ B ∧ Z ⊆ B ∧ qB.IsValid B.card ∧ BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2 ∧
        BufZeroTail bufY tw W ∧ bufY.getD 0 0 ≤ bkMaxNodes W ∧
        bkStateWords tw W + bkCheckZScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list pqY bufY *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrZ (bkCheckZScrWords tw W)
  post := fun ⟨tw, W, qB, bufY, B, Y, Z, qs1, S1, qs2, S2⟩ args r =>
    ⨆ (pqB : ℕ) (pqY : ℕ) (psubY : ℕ) (psubZ : ℕ) (pS1 : ℕ) (pS2 : ℕ) (pscrZ : ℕ),
      ⌜args = [pqB, pqY, tw, W, B.card, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrZ] ∧
        ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), r = if BufCheckYZHit qB B Y Z S1 S2 hY hZ bufY then 1 else 0⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list pqY bufY *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrZ (bkCheckZScrWords tw W)

set_option maxHeartbeats 800000 in
theorem bkCheckYZStep_meets {ws : ℕ} {prog : Program}
    {f validWrapP projP hasLeP checkZP : ℕ}
    {Tv : ℕ → ℕ → ℕ → ℕ} {Tpr : ℕ → ℕ → ℕ}
    {Tle : ℕ → ℕ → ℕ → ℕ} {Tz : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckYZStep validWrapP projP hasLeP checkZP))
    (hv : Meets ws prog validWrapP ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ => Tv tw W b))
    (hpr : Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ => Tpr tw W))
    (hle : Meets ws prog hasLeP ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ => Tle tw W qs.length))
    (hz : Meets ws prog checkZP ((bkCheckZSpec ws).withCost fun ⟨tw, W, _, _, B, _, qs2, _⟩ _ => Tz tw W B.card qs2.length)) :
    Meets ws prog f ((bkCheckYZStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, qs1, _, qs2, _⟩ _ =>
      Tv tw W B.card + Tpr tw W + Tle tw W qs1.length + Tz tw W B.card qs2.length + 100) := by
  sep_enter ⟨tw, W, qB, bufY, B, Y, Z, qs1, S1, qs2, S2⟩ with hY hZ hqB hrep1 hrep2 hzt hm_le hws
  sep_apply (show Assn.block pscrZ (bkCheckZScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkCheckZScrWords tw W⌝ * Assn.list pscrZ initS from rfl)
  sep_words
  have hscr_pos : 0 < bkCheckZScrWords tw W := by unfold bkCheckZScrWords bkStateWords; wr_omega
  have hscr_end : pscrZ + bkCheckZScrWords tw W ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pscrZ) (by assumption : initS.length = bkCheckZScrWords tw W))
  generalize hM_def : bkMaxNodes W = M0
  generalize hstW_def : bkStateWords tw W = stW0
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by
    rw [← hM_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hstW_def, ← hM_def]; unfold bkStateWords bkNodeWords; ring
  have hM_le_stW : M0 ≤ stW0 := by
    have : M0 * 1 ≤ M0 * (W + 2 * tw + 6) := Nat.mul_le_mul_left M0 (by wr_omega)
    wr_omega
  have hM0_lt : M0 < 2 ^ ws := by wr_omega
  have hW1_lt : W + 1 < 2 ^ ws := by wr_omega
  have h2W1_lt : 2 * (W + 1) < 2 ^ ws := by wr_omega
  have h2W1sq_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h7W1_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := by
    have hMpos : 0 < M0 := by wr_omega
    have : W + 2 * tw + 6 ≤ M0 * (W + 2 * tw + 6) := Nat.le_mul_of_pos_left _ hMpos
    wr_omega
  have hM0nw_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hstW_lt : stW0 < 2 ^ ws := by wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hz_ge : stW0 + bkWorkScrWords tw W ≤ bkCheckZScrWords tw W := by
    rw [← hstW_def]; unfold bkCheckZScrWords; wr_omega
  have hsplit_z : Assn.block pscrZ (bkCheckZScrWords tw W) =
      Assn.block pscrZ stW0 *
      Assn.block (pscrZ + stW0) (bkWorkScrWords tw W) *
      Assn.block (pscrZ + (stW0 + bkWorkScrWords tw W))
        (bkCheckZScrWords tw W - (stW0 + bkWorkScrWords tw W)) := by
    rw [block_prefix_split pscrZ (stW0 + bkWorkScrWords tw W) (bkCheckZScrWords tw W) hz_ge, Assn.block_add]
  have hwk_pos : 1 ≤ bkWorkScrWords tw W := by
    unfold bkWorkScrWords bkProjScratchWords; dsimp only; wr_omega
  have hpwork_ws : pscrZ + stW0 < 2 ^ ws := by wr_omega
  have hwk_v : bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws := by
    unfold bkCheckZScrWords at hws; wr_omega
  have hpr_le_wk : bkProjScratchWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hch_le_wk : bkCharScrWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hws_pr : bkStateWords tw W + bkProjScratchWords tw W + 64 < 2 ^ ws := by wr_omega
  have hws_le : bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws := by wr_omega
  have hbuf_len : bufY.length = bkStateWords tw W := hzt.1
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step -- pqProj := pscrZ
  sep_step -- pwork := pqProj + stW
  sep_apply hsplit_z
  sep_step -- ok := validWrapP
  sep_step -- if ok == 1
  · have hval_ok : BufValid bufY tw W B.card := by
      by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
    obtain ⟨qY, hqY_eq, hqY_val⟩ := (bufValid_iff_exists_encodeBKState hzt).mp hval_ok
    sep_apply (congrArg (Assn.list pqY) hqY_eq)
    sep_apply (block_prefix_split (pscrZ + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk)
    sep_apply (show Assn.block pscrZ stW0 = Assn.block pscrZ (bkStateWords tw W) from by rw [hstW_def])
    sep_step -- seq_assoc
    sep_step from ⟨tw, W, qY, B, Y, 0⟩ -- projP
    sep_apply (block_prefix_split (pscrZ + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk).symm
    generalize hqP_def : projectCharModel tw W (decide (0 ≠ 0)) qY B Y hY hqY_val = qP
    have hqP_eq : qP = projectCharModel tw W false qY B Y hY hqY_val := by rw [← hqP_def]; rfl
    sep_apply (block_prefix_split (pscrZ + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk)
    sep_step -- seq_assoc
    sep_step from ⟨tw, W, qs1, qP⟩ -- hasLeP
    sep_apply (block_prefix_split (pscrZ + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk).symm
    have hproj_len : (encodeBKState tw W qP).length = stW0 := by rw [← hstW_def]; exact encodeBKState_length tw W qP
    sep_apply (Assn.list_le_block (a := pscrZ) hproj_len)
    sep_apply hsplit_z.symm
    sep_step -- if ok == 1 (hasLeP)
    · have hle_buf : ∃ q ∈ qs1, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qP) tw W 1 := by
        by_contra hno; rw [ite_eq_right hno] at hok_1; wr_omega
      have hle_S1 : ∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qY B Y hY hqY_val) := by
        rcases hle_buf with ⟨q, hq_mem, hrel⟩
        rw [hqP_eq] at hrel
        have hle_m := (bufCharRel_encodeBKState_le_iff q _).mp hrel
        have hiso := projectCharModel_iso tw W false qY B Y hY hqY_val
        exact (bkStateSetRep_le_iff hrep1).mp ⟨q, hq_mem, (bkCharIso_bkCharLe_iff (bkCharIso_refl q) hiso).mp hle_m⟩
      sep_step -- seq_assoc
      sep_step from ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ with hok_2 -- checkZP
      sep_apply (congrArg (Assn.list pqY) hqY_eq.symm)
      sep_step -- if ok == 1 (checkZP)
      · have hhasZ : BKHasJoinZ B Z S2 hZ qB qY := by
          by_contra hno; have h0 := hok_2 hZ; rw [ite_eq_right hno] at h0; wr_omega
        have hhit : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY :=
          fun _ _ => ⟨qY, hqY_val, hqY_eq, hle_S1, hhasZ⟩
        have hret1 : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), 1 = if BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY then 1 else 0 :=
          fun hY' hZ' => (ite_eq_left (hhit hY' hZ')).symm
        sep_step -- return 1
      · have hnot_z : ¬ BKHasJoinZ B Z S2 hZ qB qY := by
          intro hhasZ; have h1 := hok_2 hZ; rw [ite_eq_left hhasZ] at h1; wr_omega
        have hmiss : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), ¬ BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY := by
          rintro _ _ ⟨qY', _, heq', _, hz'⟩
          have hqeq : qY = qY' := encodeBKState_injective tw W (hqY_eq.symm.trans heq')
          subst hqeq; exact hnot_z hz'
        have hret0 : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), 0 = if BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY then 1 else 0 :=
          fun hY' hZ' => (ite_eq_right (hmiss hY' hZ')).symm
        sep_step -- skip
        sep_step -- return 0
    · have hnot_le : ¬ ∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qY B Y hY hqY_val) := by
        intro hle_S1
        obtain ⟨q, hq_mem, hle_c⟩ := (bkStateSetRep_le_iff hrep1).mpr hle_S1
        have hiso := projectCharModel_iso tw W false qY B Y hY hqY_val
        have hle_m := (bkCharIso_bkCharLe_iff (bkCharIso_refl q) (bkCharIso_symm hiso)).mp hle_c
        have hrel : ∃ q ∈ qs1, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qP) tw W 1 := by
          refine ⟨q, hq_mem, ?_⟩; rw [hqP_eq]; exact (bufCharRel_encodeBKState_le_iff q _).mpr hle_m
        rw [ite_eq_left hrel] at hok_1; wr_omega
      have hmiss : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), ¬ BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY := by
        rintro _ _ ⟨qY', _, heq', hle', _⟩
        have hqeq : qY = qY' := encodeBKState_injective tw W (hqY_eq.symm.trans heq')
        subst hqeq; exact hnot_le hle'
      have hret0 : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), 0 = if BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY then 1 else 0 :=
        fun hY' hZ' => (ite_eq_right (hmiss hY' hZ')).symm
      sep_apply (congrArg (Assn.list pqY) hqY_eq.symm)
      sep_step -- skip
      sep_step -- return 0
  · have hnot_val : ¬ BufValid bufY tw W B.card := by
      intro hv'; rw [ite_eq_left hv'] at hok; wr_omega
    have hmiss : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), ¬ BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY := by
      rintro _ _ ⟨qY', hqY', heq', _, _⟩
      exact hnot_val ((bufValid_iff_exists_encodeBKState hzt).mpr ⟨qY', heq', hqY'⟩)
    have hret0 : ∀ (hY' : Y ⊆ B) (hZ' : Z ⊆ B), 0 = if BufCheckYZHit qB B Y Z S1 S2 hY' hZ' bufY then 1 else 0 :=
      fun hY' hZ' => (ite_eq_right (hmiss hY' hZ')).symm
    sep_apply hsplit_z.symm
    sep_step -- skip
    sep_step -- return 0

end BKCheckYZStep

end MinorDecomp.Dyn
