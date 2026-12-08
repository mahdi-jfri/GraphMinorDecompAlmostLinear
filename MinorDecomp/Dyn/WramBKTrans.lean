module

public import MinorDecomp.Dyn.WramBKCheckYZ
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Unified Candidate Tester (`bkCheckCand`) for `bkAutomatonDet`

Implements and verifies `bkCheckCand` (`bkCheckCand_meets`), covering
`arity = 0` (`init`), `arity = 1` (1-child `trans`), and `arity = 2` (2-child `trans`), and
re-exports `WramBKTransBase`, `WramBKCheckZ`, and `WramBKCheckYZ`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKCheckCand

wram_def bkCheckCand (validWrapP edgesCovP projP hasLeP checkYZP : ℕ)
    (arity, pqB, tw, W, b, padj, psubY, psubZ, pS1, len1, pS2, len2, pscrYZ) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  pqProj := pscrYZ
  pwork := pqProj + stW
  ok := validWrapP(pqB, tw, W, b, pwork)
  if ok == 0 { return 0 }
  ok := edgesCovP(pqB, tw, W, b, padj)
  if ok == 0 { return 0 }
  if arity == 0 { return 1 }
  if arity == 1 {
    _r := projP(pqB, tw, W, 0, psubY, pqProj, pwork)
    ok := hasLeP(pS1, len1, pqProj, tw, W, pwork)
    return ok
  }
  ok := checkYZP(pqB, tw, W, b, psubY, psubZ, pS1, len1, pS2, len2, pscrYZ)
  return ok
}

noncomputable def bkCheckCandSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, ℕ × List ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, arity, buf, B, Y, Z, J, qs1, S1, qs2, S2⟩ args =>
    ⨆ (pqB : ℕ) (padj : ℕ) (psubY : ℕ) (psubZ : ℕ) (pS1 : ℕ) (pS2 : ℕ) (pscrYZ : ℕ),
      ⌜args = [arity, pqB, tw, W, B.card, padj, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrYZ] ∧
        buf.length = bkStateWords tw W ∧ BufZeroTail buf tw W ∧
        B.card ≤ W + 1 ∧ Y ⊆ B ∧ Z ⊆ B ∧ BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2 ∧
        bkStateWords tw W + bkCheckYZScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB buf *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrYZ (bkCheckYZScrWords tw W)
  post := fun ⟨tw, W, arity, buf, B, Y, Z, J, qs1, S1, qs2, S2⟩ args r =>
    ⨆ (pqB : ℕ) (padj : ℕ) (psubY : ℕ) (psubZ : ℕ) (pS1 : ℕ) (pS2 : ℕ) (pscrYZ : ℕ),
      ⌜args = [arity, pqB, tw, W, B.card, padj, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrYZ] ∧
        ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B),
          r = if (∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
                buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB)
              then 1 else 0⌝ *
        Assn.list pqB buf *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrYZ (bkCheckYZScrWords tw W)

set_option maxHeartbeats 1200000 in
theorem bkCheckCand_meets {ws : ℕ} {prog : Program}
    {f validWrapP edgesCovP projP hasLeP checkYZP : ℕ}
    {Tv : ℕ → ℕ → ℕ → ℕ} {Te : ℕ → ℕ → ℕ} {Tpr : ℕ → ℕ → ℕ}
    {Tle : ℕ → ℕ → ℕ → ℕ} {Tyz : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckCand validWrapP edgesCovP projP hasLeP checkYZP))
    (hv : Meets ws prog validWrapP ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ => Tv tw W b))
    (he : Meets ws prog edgesCovP ((bkEdgesCovSpec ws).withCost fun (buf, _, _, b, _) _ => Te b (buf.getD 0 0)))
    (hpr : Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ => Tpr tw W))
    (hle : Meets ws prog hasLeP ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ => Tle tw W qs.length))
    (hyz : Meets ws prog checkYZP ((bkCheckYZSpec ws).withCost fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ _ =>
      Tyz tw W B.card qs1.length qs2.length))
    (he_mono : ∀ b m1 m2, m1 ≤ m2 → Te b m1 ≤ Te b m2) :
    Meets ws prog f ((bkCheckCandSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, qs1, _, qs2, _⟩ _ =>
      Tv tw W B.card + Te B.card (bkMaxNodes W) + Tpr tw W + Tle tw W qs1.length +
        Tyz tw W B.card qs1.length qs2.length + 140) := by
  sep_enter ⟨tw, W, arity, buf, B, Y, Z, J, qs1, S1, qs2, S2⟩ with hlen hzt hbW hY hZ hrep1 hrep2 hws
  sep_apply (show Assn.block pscrYZ (bkCheckYZScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkCheckYZScrWords tw W⌝ * Assn.list pscrYZ initS from rfl)
  sep_words
  have hscr_pos : 0 < bkCheckYZScrWords tw W := by unfold bkCheckYZScrWords bkStateWords; wr_omega
  have hscr_end : pscrYZ + bkCheckYZScrWords tw W ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by rw [h]; exact hscr_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pscrYZ) h)
  let M0 := bkMaxNodes W
  have hM0_def : bkMaxNodes W = M0 := rfl
  generalize hstW_def : bkStateWords tw W = stW0
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_omega
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hstW_lt : stW0 < 2 ^ ws := by wr_omega
  have hyz_ge : stW0 + bkWorkScrWords tw W ≤ bkCheckYZScrWords tw W := by
    unfold bkCheckYZScrWords bkCheckZScrWords; rw [hstW_def]; wr_omega
  have hwk_pos : 0 < bkWorkScrWords tw W := by unfold bkWorkScrWords bkValidScrWords; wr_omega
  have hpscr_stW_lt : pscrYZ + stW0 < 2 ^ ws := by wr_omega
  have hwk_v : bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws := by
    unfold bkCheckYZScrWords bkCheckZScrWords at hws; wr_omega
  have hpr_le_wk : bkProjScratchWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hch_le_wk : bkCharScrWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hws_pr : bkStateWords tw W + bkProjScratchWords tw W + 64 < 2 ^ ws := by wr_omega
  have hws_le : bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws := by wr_omega
  have hbb_le : B.card * B.card ≤ bkWorkScrWords tw W := by
    have h1 : B.card * B.card ≤ (W + 1) * (W + 1) := Nat.mul_le_mul hbW hbW
    have h2 : (W + 1) * (W + 1) ≤ bkMaxNodes W * bkMaxNodes W := by
      have : W + 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_nlinarith
      exact Nat.mul_le_mul this this
    unfold bkWorkScrWords bkValidScrWords; wr_omega
  have hws_e : bkStateWords tw W + B.card * B.card + 16 < 2 ^ ws := by wr_omega
  have hadj_len : (encodeBndAdj B J).length = B.card * B.card := by simp [encodeBndAdj]
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step -- pqProj := pscrYZ
  sep_step -- pwork := pscrYZ + stW0
  have hsplit_yz : Assn.block pscrYZ (bkCheckYZScrWords tw W) =
      Assn.block pscrYZ stW0 *
      Assn.block (pscrYZ + stW0) (bkWorkScrWords tw W) *
      Assn.block (pscrYZ + (stW0 + bkWorkScrWords tw W)) (bkCheckYZScrWords tw W - (stW0 + bkWorkScrWords tw W)) := by
    rw [block_prefix_split pscrYZ (stW0 + bkWorkScrWords tw W) (bkCheckYZScrWords tw W) hyz_ge, Assn.block_add]
  sep_apply hsplit_yz
  sep_step -- ok := validWrapP
  sep_step -- if ok == 0
  · have hnot_v : ¬ BufValid buf tw W B.card := by
      intro hyes; rw [ite_eq_left hyes] at hok; wr_omega
    have hno : ¬ ∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
        buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB := by
      rintro ⟨qB, hqB, heq, _⟩
      exact hnot_v ((bufValid_iff_exists_encodeBKState hzt).mpr ⟨qB, heq, hqB⟩)
    sep_apply hsplit_yz.symm
    have hret0 : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B),
        0 = if (∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
          buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB) then 1 else 0 :=
      fun _ _ => (ite_eq_right hno).symm
    sep_step -- return 0
  · have hval_ok : BufValid buf tw W B.card := by
      by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
    obtain ⟨qB, hqB_eq, hqB_val⟩ := (bufValid_iff_exists_encodeBKState hzt).mp hval_ok
    have hbuf_m_le : buf.getD 0 0 ≤ bkMaxNodes W := by
      rw [hqB_eq, encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qB.1.2
    have hTe_le := he_mono B.card (buf.getD 0 0) (bkMaxNodes W) hbuf_m_le
    sep_step -- skip
    sep_step -- ok := edgesCovP
    sep_step -- if ok == 0
    · have hnot_ec : ¬ BKEdgesCovered B J qB := by
        intro hec
        have hec_buf : BufEdgesCov buf tw W B.card (encodeBndAdj B J) := by
          rw [hqB_eq]; exact (bufEdgesCov_encodeBKState_iff qB hbW).mpr hec
        rw [ite_eq_left hec_buf] at hok_1; wr_omega
      have hno : ¬ ∃ (qB' : BKState tw W) (hqB' : qB'.IsValid B.card),
          buf = encodeBKState tw W qB' ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB' hqB' := by
        rintro ⟨qB', _, heq', hcand'⟩
        have hqeq : qB' = qB := encodeBKState_injective tw W (heq'.symm.trans hqB_eq)
        subst hqeq; exact hnot_ec hcand'.1
      sep_apply hsplit_yz.symm
      have hret0 : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B),
          0 = if (∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
            buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB) then 1 else 0 :=
        fun _ _ => (ite_eq_right hno).symm
      sep_step -- return 0
    · have hec_buf : BufEdgesCov buf tw W B.card (encodeBndAdj B J) := by
        by_contra hno; rw [ite_eq_right hno] at hok_1; wr_omega
      have hec : BKEdgesCovered B J qB := by
        rw [hqB_eq] at hec_buf; exact (bufEdgesCov_encodeBKState_iff qB hbW).mp hec_buf
      sep_step -- skip
      sep_step -- if arity == 0
      · have hyes : ∃ (qB' : BKState tw W) (hqB' : qB'.IsValid B.card),
            buf = encodeBKState tw W qB' ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB' hqB' :=
          ⟨qB, hqB_val, hqB_eq, hec, by simp [hcond_2]⟩
        sep_apply hsplit_yz.symm
        have hret1 : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B),
            1 = if (∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
              buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB) then 1 else 0 :=
          fun _ _ => (ite_eq_left hyes).symm
        sep_step -- return 1
      · sep_step -- skip
        sep_step -- if arity == 1
        · sep_apply (congrArg (Assn.list pqB) hqB_eq)
          sep_apply (block_prefix_split (pscrYZ + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk)
          sep_apply (show Assn.block pscrYZ stW0 = Assn.block pscrYZ (bkStateWords tw W) from by rw [hstW_def])
          sep_step -- seq_assoc
          sep_step from ⟨tw, W, qB, B, Y, 0⟩ -- projP
          sep_apply (block_prefix_split (pscrYZ + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk).symm
          generalize hqP_def : projectCharModel tw W (decide (0 ≠ 0)) qB B Y hY hqB_val = qP
          have hqP_eq : qP = projectCharModel tw W false qB B Y hY hqB_val := by rw [← hqP_def]; rfl
          sep_apply (block_prefix_split (pscrYZ + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk)
          sep_step -- seq_assoc
          sep_step from ⟨tw, W, qs1, qP⟩ -- hasLeP
          sep_apply (block_prefix_split (pscrYZ + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk).symm
          have hproj_len : (encodeBKState tw W qP).length = stW0 := by
            rw [← hstW_def]; exact encodeBKState_length tw W qP
          sep_apply (Assn.list_le_block (a := pscrYZ) hproj_len)
          sep_apply hsplit_yz.symm
          sep_apply (congrArg (Assn.list pqB) hqB_eq.symm)
          have hiff : (∃ q ∈ qs1, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qP) tw W 1) ↔
              (∃ (qB' : BKState tw W) (hqB' : qB'.IsValid B.card),
                buf = encodeBKState tw W qB' ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB' hqB') := by
            constructor
            · rintro ⟨q, hq_mem, hrel⟩
              rw [hqP_eq] at hrel
              have hle_m := (bufCharRel_encodeBKState_le_iff q _).mp hrel
              have hiso := projectCharModel_iso tw W false qB B Y hY hqB_val
              have hle_S1 := (bkStateSetRep_le_iff hrep1).mp ⟨q, hq_mem, (bkCharIso_bkCharLe_iff (bkCharIso_refl q) hiso).mp hle_m⟩
              exact ⟨qB, hqB_val, hqB_eq, hec, by simp [hcond_3, hle_S1]⟩
            · rintro ⟨qB', hqB', heq', hcand'⟩
              have hqeq : qB' = qB := encodeBKState_injective tw W (heq'.symm.trans hqB_eq)
              subst qB'
              have hle_S1 : ∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qB B Y hY hqB_val) := by
                have := hcand'.2; simp [hcond_3] at this
                rcases this with ⟨a, b, hm, hl⟩; exact ⟨⟨a, b⟩, hm, hl⟩
              obtain ⟨q, hq_mem, hle_c⟩ := (bkStateSetRep_le_iff hrep1).mpr hle_S1
              have hiso := projectCharModel_iso tw W false qB B Y hY hqB_val
              have hle_m := (bkCharIso_bkCharLe_iff (bkCharIso_refl q) (bkCharIso_symm hiso)).mp hle_c
              rw [hqP_eq]; exact ⟨q, hq_mem, (bufCharRel_encodeBKState_le_iff q _).mpr hle_m⟩
          have hret : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B),
              ok_2 = if (∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
                buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB) then 1 else 0 := by
            intro _ _; rw [hok_2, if_congr hiff rfl rfl]
          sep_step -- return ok
        · sep_step -- skip
          sep_apply hsplit_yz.symm
          sep_apply (congrArg (Assn.list pqB) hqB_eq)
          sep_step from ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ with hok_2 -- checkYZP
          sep_apply (congrArg (Assn.list pqB) hqB_eq.symm)
          have hiff : BKHasJoinYZ B Y Z S1 S2 hY hZ qB ↔
              (∃ (qB' : BKState tw W) (hqB' : qB'.IsValid B.card),
                buf = encodeBKState tw W qB' ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB' hqB') := by
            constructor
            · intro hhasYZ
              exact ⟨qB, hqB_val, hqB_eq, hec, by simp [hcond_2, hcond_3, hhasYZ]⟩
            · rintro ⟨qB', hqB', heq', hcand'⟩
              have hqeq : qB' = qB := encodeBKState_injective tw W (heq'.symm.trans hqB_eq)
              subst qB'
              have := hcand'.2; simp [hcond_2, hcond_3] at this; exact this
          have hret : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B),
              ok_2 = if (∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
                buf = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB) then 1 else 0 := by
            intro _ _; rw [hok_2 hY hZ, if_congr hiff rfl rfl]
          sep_step -- return ok

end BKCheckCand

end MinorDecomp.Dyn
