module

public import MinorDecomp.Dyn.WramBKCheckZStep

/-!
# Word-RAM Inner Same-Trunk Join Search (`bkCheckZ`)

Implements and verifies `bkCheckZ` (`bkCheckZ_meets`), the inner
1-`while`-loop existential search over `seqZ` on `qB`'s fixed trunk calling `bkCheckZStep`
(`BKAutomaton.lean`, `[Dyn2023, Lemma A.3]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKCheckZ

/-- 1-`while`-loop existential search over `seqZ` on `qB`'s trunk: returns `1` iff
`BKHasJoinZ B Z S₂ hZ qB qY`. -/
wram_def bkCheckZ (copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ)
    (pqB, pqY, tw, W, b, psubZ, pS2, len2, pscrZ) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  seqCap := M * (2 * tw + 4)
  pqZ := pscrZ
  pqProj := pqZ + stW
  pseqZ := pqProj + stW
  pseqZB := pseqZ + seqCap
  pwork := pseqZB + seqCap
  _r := copySliceP(pqB, 0, pqZ, 0, stW)
  m := mem[pqB]
  L := m * (2 * tw + 4)
  _r := fillP(pseqZ, L, 0)
  _r := seqBoundsP(pseqZB, tw, m)
  more := 1
  while more {
    _r := loadSeqsP(pqZ, pseqZ, tw, W, m)
    ok := stepP(pqB, pqY, pqZ, tw, W, b, psubZ, pS2, len2, pqProj, pwork)
    if ok == 1 { return 1 }
    more := odoP(pseqZ, pseqZB, L)
    _r := 0
  }
  return 0
}

noncomputable def bkCheckZSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × BKState tw W × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ args =>
    ⨆ (pqB : ℕ) (pqY : ℕ) (psubZ : ℕ) (pS2 : ℕ) (pscrZ : ℕ),
      ⌜args = [pqB, pqY, tw, W, B.card, psubZ, pS2, qs2.length, pscrZ] ∧
        Z ⊆ B ∧ qB.IsValid B.card ∧ qY.IsValid B.card ∧ BKStateSetRep qs2 S2 ∧
        bkStateWords tw W + bkCheckZScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list pqY (encodeBKState tw W qY) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrZ (bkCheckZScrWords tw W)
  post := fun ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ args r =>
    ⨆ (pqB : ℕ) (pqY : ℕ) (psubZ : ℕ) (pS2 : ℕ) (pscrZ : ℕ),
      ⌜args = [pqB, pqY, tw, W, B.card, psubZ, pS2, qs2.length, pscrZ] ∧
        ∀ hZ : Z ⊆ B, r = if BKHasJoinZ B Z S2 hZ qB qY then 1 else 0⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list pqY (encodeBKState tw W qY) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrZ (bkCheckZScrWords tw W)

set_option maxHeartbeats 800000 in
theorem bkCheckZ_meets {ws : ℕ} {prog : Program}
    {f copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ}
    {Tcs Tfill Todo : ℕ → ℕ} {Tsb Tls : ℕ → ℕ → ℕ} {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckZ copySliceP fillP seqBoundsP loadSeqsP stepP odoP))
    (hcs : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcs x.2.2.2.2))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hsb : Meets ws prog seqBoundsP ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ => Tsb tw m))
    (hls : Meets ws prog loadSeqsP ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ => Tls tw m))
    (hstep : Meets ws prog stepP ((bkCheckZStepSpec ws).withCost fun ⟨tw, W, _, _, _, B, _, qs2, _⟩ _ => Tstep tw W B.card qs2.length))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b)
    (hsb_mono : ∀ tw m1 m2, m1 ≤ m2 → Tsb tw m1 ≤ Tsb tw m2)
    (hls_mono : ∀ tw m1 m2, m1 ≤ m2 → Tls tw m1 ≤ Tls tw m2)
    (hodo_mono : ∀ a b, a ≤ b → Todo a ≤ Todo b) :
    Meets ws prog f ((bkCheckZSpec ws).withCost fun ⟨tw, W, _, _, B, _, qs2, _⟩ _ =>
      let M := bkMaxNodes W
      let Lmax := M * (2 * tw + 4)
      let Pmax := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
      let step := Tls tw M + Tstep tw W B.card qs2.length + Todo Lmax + 120
      Tcs (bkStateWords tw W) + Tfill Lmax + Tsb tw M + Pmax * step + 160) := by
  sep_enter ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ with hZ hqB hqY hrep2 hws
  sep_apply (show Assn.block pscrZ (bkCheckZScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkCheckZScrWords tw W⌝ * Assn.list pscrZ initS from rfl)
  sep_words
  have hscr_pos : 0 < bkCheckZScrWords tw W := by unfold bkCheckZScrWords bkStateWords; wr_omega
  have hscr_end : pscrZ + bkCheckZScrWords tw W ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [h]; exact hscr_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pscrZ) h)
  let M0 := bkMaxNodes W
  have hM0_def : bkMaxNodes W = M0 := rfl
  generalize hstW_def : bkStateWords tw W = stW0
  generalize hSC_def : M0 * (2 * tw + 4) = SC0
  wr_set m := qB.1.1
  have hmM : m ≤ M0 := by rw [← hM0_def]; exact Nat.lt_succ_iff.mp qB.1.2
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hscr_sum : bkCheckZScrWords tw W = stW0 + stW0 + SC0 + SC0 + bkWorkScrWords tw W := by
    unfold bkCheckZScrWords; rw [hstW_def, hM0_def]
    have : 2 * M0 * (2 * tw + 4) = 2 * SC0 := by rw [← hSC_def]; ring
    wr_omega
  have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_omega
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hstW_lt : stW0 < 2 ^ ws := by wr_omega
  have h2tw4_lt : 2 * tw + 4 < 2 ^ ws := by wr_omega
  have hSC_lt : SC0 < 2 ^ ws := by wr_omega
  have hwk_pos : 0 < bkWorkScrWords tw W := by unfold bkWorkScrWords bkValidScrWords; wr_omega
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step; rw [hSC_def] at hseqCap; subst seqCap
  sep_step -- pqZ := pscrZ
  sep_step -- pqProj := pscrZ + stW0
  sep_step -- pseqZ := pqProj + stW0
  sep_step -- pseqZB := pseqZ + SC0
  sep_step -- pwork := pseqZB + SC0
  have hL_le_SC : m * (2 * tw + 4) ≤ SC0 := by rw [← hSC_def]; exact Nat.mul_le_mul_right _ hmM
  have hsplit_scr : Assn.block pscrZ (bkCheckZScrWords tw W) =
      Assn.block pscrZ stW0 *
      Assn.block (pscrZ + stW0) stW0 *
      Assn.block pseqZ (m * (2 * tw + 4)) * Assn.block (pseqZ + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)) *
      Assn.block (pseqZ + SC0) (m * (2 * tw + 4)) * Assn.block (pseqZ + SC0 + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)) *
      Assn.block pwork (bkWorkScrWords tw W) := by
    have htot : bkCheckZScrWords tw W = stW0 + (stW0 + (SC0 + (SC0 + bkWorkScrWords tw W))) := by wr_omega
    rw [htot]; repeat rw [Assn.block_add]
    rw [← hpseqZ, ← hpwork]
    rw [block_prefix_split pseqZ (m * (2 * tw + 4)) SC0 hL_le_SC,
      block_prefix_split (pseqZ + SC0) (m * (2 * tw + 4)) SC0 hL_le_SC]
    ac_rfl
  sep_apply hsplit_scr
  sep_apply (show Assn.block pscrZ stW0 =
    ⨆ initZ : List ℕ, ⌜initZ.length = stW0⌝ * Assn.list pscrZ initZ from rfl)
  have hqB_len : (encodeBKState tw W qB).length = stW0 := by rw [← hstW_def]; exact encodeBKState_length tw W qB
  sep_step -- copySliceP
  have hcopied : initZ.take 0 ++ (((encodeBKState tw W qB).drop 0).take stW0 ++ initZ.drop (0 + stW0)) =
      encodeBKState tw W qB := by
    simp [List.take_of_length_le (le_of_eq hqB_len), List.drop_eq_nil_of_le (le_of_eq h_1)]
  sep_apply (show Assn.list pscrZ (initZ.take 0 ++ (((encodeBKState tw W qB).drop 0).take stW0 ++ initZ.drop (0 + stW0))) =
      Assn.list pscrZ (encodeBKState tw W qB) from by rw [hcopied])
  have hqB_pos : 0 < (encodeBKState tw W qB).length := by rw [encodeBKState_length]; unfold bkStateWords; wr_omega
  have hqB_0 : (encodeBKState tw W qB)[0]'hqB_pos = m := encodeBKState_getElem_zero tw W qB
  sep_step -- m := mem[pqB]
  rw [hqB_0] at hm_1; subst m_1
  generalize hL0_def : m * (2 * tw + 4) = L0
  have hL0_le_SC : L0 ≤ SC0 := by rw [← hL0_def]; exact hL_le_SC
  have hL0_lt : L0 < 2 ^ ws := by wr_omega
  sep_step; rw [hL0_def] at hL; subst L
  sep_apply (show Assn.block pseqZ (m * (2 * tw + 4)) =
    ⨆ initSeq : List ℕ, ⌜initSeq.length = L0⌝ * Assn.list pseqZ initSeq from by rw [hL0_def]; rfl)
  sep_step -- fillP
  sep_apply (show Assn.list pseqZ (List.replicate initSeq.length 0) =
    Assn.list pseqZ (List.replicate L0 0) from by rw [h_2])
  have h2tw_le_stW : 2 * tw + 4 ≤ stW0 := by
    have h1 : 0 < bkMaxNodes W := by unfold bkMaxNodes; positivity
    have h2 := Nat.le_mul_of_pos_left (W + 2 * tw + 6) h1
    rw [← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hsb_ws : m * (2 * tw + 4) + 2 * tw + 16 < 2 ^ ws := by rw [hL0_def]; wr_omega
  sep_step -- seqBoundsP
  sep_step -- more := 1
  generalize hbs_def : bkSeqOdoBounds tw m = bs
  have hbs_len : bs.length = L0 := by rw [← hbs_def, ← hL0_def]; exact bkSeqOdoBounds_length tw m
  have hbs_pos : ∀ x ∈ bs, 0 < x := by rw [← hbs_def]; exact bkSeqOdoBounds_pos tw m
  have hprod_pos : 0 < bs.prod := odoProd_pos hbs_pos
  have hprod_le : bs.prod ≤ ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 := by
    rw [← hbs_def, bkSeqOdoBounds_prod]
    exact Nat.pow_le_pow_right (by positivity) hmM
  generalize hstepC_def : Tls tw M0 + Tstep tw W B.card qs2.length + Todo SC0 + 120 = stepC
  have hTls_le : Tls tw m ≤ Tls tw M0 := hls_mono tw m M0 hmM
  have hTsb_le : Tsb tw m ≤ Tsb tw M0 := hsb_mono tw m M0 hmM
  have hTfill_le : Tfill L0 ≤ Tfill SC0 := hfill_mono L0 SC0 hL0_le_SC
  have hTodo_le : Todo L0 ≤ Todo SC0 := hodo_mono L0 SC0 hL0_le_SC
  have hwk_v : bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws := by
    unfold bkCheckZScrWords at hws; wr_omega
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pqB, pqY, tw, W, B.card, psubZ, pS2, qs2.length, pscrZ, M0, stW0, SC0, pscrZ, pscrZ + stW0,
        pseqZ, pseqZ + SC0, pwork, st.2.2.2.1, m, L0, st.1, st.2.2.2.2],
      BKCheckZInv qB qY B Z S2 hZ bs st.1 st.2.1 st.2.2.1,
      (if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0) * stepC + 12,
      [Assn.list pqB (encodeBKState tw W qB),
       Assn.list pqY (encodeBKState tw W qY),
       Assn.list psubZ (subIndicator W B Z),
       Assn.list pS2 (encodeBKStateList tw W qs2),
       Assn.list pscrZ st.2.2.1,
       Assn.block (pscrZ + stW0) stW0,
       Assn.list pseqZ st.2.1,
       Assn.block (pseqZ + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)),
       Assn.list (pseqZ + SC0) bs,
       Assn.block (pseqZ + SC0 + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)),
       Assn.block pwork (bkWorkScrWords tw W)]⟩ : SInv))
    (fun st => if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0)
    from (1, List.replicate L0 0, encodeBKState tw W qB, 0, 0)
    with ⟨more, cur, bufZ, r0, ok0⟩
  · rw [BKCheckZInv_def] at hinv
    rcases hinv with ⟨hinv_0, hinv_1, hinv_2, hinv_3, hinv_4, hinv_5, hinv_6, hinv_7⟩
    have hmore1 : more = 1 := by wr_omega
    have hcur_len : cur.length = m * (2 * tw + 4) := by rw [hinv_1.1, hbs_len, ← hL0_def]
    have hval_lt : odoVal cur bs < bs.prod := odoVal_lt_prod hinv_1
    have hmeas_pos : 0 < bs.prod - odoVal cur bs := by wr_omega
    have hzt_next := bkLoadSeqsLoop_zeroTail hinv_3 hinv_4 (Nat.lt_succ_iff.mp qB.1.2) hcur_len
    wr_set bufZ' := bkLoadSeqsLoop bufZ cur tw W m
    have hzt_next1 : BufZeroTail bufZ' tw W := hzt_next.1
    have hbufZ'_len : bufZ'.length = bkStateWords tw W := hzt_next.1.1
    have hbufZ'_m_le : bufZ'.getD 0 0 ≤ bkMaxNodes W := by rw [hzt_next.2]; exact Nat.lt_succ_iff.mp qB.1.2
    have hbufZ'_pres : ∀ i < m, ∀ r < W + 2,
        bufZ'.getD (1 + i * bkNodeWords tw W + r) 0 =
          (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0 := fun i hi r hr => by
      rw [bkLoadSeqsLoop_pres_prefix hinv_2 (Nat.lt_succ_iff.mp qB.1.2) hcur_len i hi r hr]
      exact hinv_5 i hi r hr
    have hbufZ'_eq_of_flat : ∀ (seqZ : Fin m → BKTypicalSeq tw),
        cur = bkFlatSeqs seqZ →
        BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) B.card →
        bufZ' = encodeBKState tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ :=
      fun seqZ hcur_f hqzB => bkLoadSeqsLoop_eq_encode_of_flat hinv_3 hinv_4 hinv_5 hcur_len seqZ hcur_f hqzB
    have hcur_miss_step : (¬ BufCheckZHit qB qY B Z S2 hZ bufZ') →
        ∀ (seqZ : Fin m → BKTypicalSeq tw)
          (hqzB : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) B.card),
          odoVal (bkFlatSeqs seqZ) bs < odoVal cur bs + 1 →
          ¬ (BufJoinSame (encodeBKState tw W qY)
              (encodeBKState tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W))
              (encodeBKState tw W qB) tw W ∧
            ∃ q₂ ∈ S2, BKCharLe q₂
              (projectChar tw W false (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) B Z hZ hqzB)) := by
      intro hmiss_cur seqZ hqzB hlt_succ ⟨hjs, hle⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt_succ) with hlt' | heq_v
      · exact hinv_6 hmore1 seqZ hqzB hlt' ⟨hjs, hle⟩
      · have hodo_f : OdoValid (bkFlatSeqs seqZ) bs := by
          rw [← hbs_def]; exact (bkFlatSeqs_odoValid_and_load qB seqZ hqzB).1
        have hcur_f : cur = bkFlatSeqs seqZ := (odoVal_injective hodo_f hinv_1 heq_v).symm
        exact hmiss_cur ⟨⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩, hqzB, hbufZ'_eq_of_flat seqZ hcur_f hqzB, hjs, hle⟩
    have hstep_spec := odoNextModel_spec hinv_1
    have hcur_len' : cur.length = L0 := by rw [hcur_len, hL0_def]
    have hmeas_dec : (if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0) <
        (if more = 1 then bs.prod - odoVal cur bs else 0) := by
      cases hm_b : (odoNextModel cur bs).1 with
      | true => have hv_eq := hstep_spec.2.2.1 hm_b; simp only [↓reduceIte, hmore1, hv_eq]; wr_omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, hmore1]; wr_omega
    have hcred_dec : (if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0) * stepC ≤
        (bs.prod - odoVal cur bs - 1) * stepC := by
      cases hm_b : (odoNextModel cur bs).1 with
      | true =>
        have hv_eq := hstep_spec.2.2.1 hm_b
        simp only [↓reduceIte, hv_eq]
        have h1 : bs.prod - (odoVal cur bs + 1) = bs.prod - odoVal cur bs - 1 := by wr_omega
        rw [h1]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, Nat.zero_mul]; exact Nat.zero_le _
    have hcred_dec' : ((if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0 : ℕ) : ℤ) * (stepC : ℤ) ≤
        ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by exact_mod_cast hcred_dec
    have hsc : (stepC : ℤ) = Tls tw M0 + Tstep tw W B.card qs2.length + Todo SC0 + 120 := by
      rw [← hstepC_def]; push_cast; ring
    have hstep_mul : ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) =
        (stepC : ℤ) + ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by
      have : bs.prod - odoVal cur bs = 1 + (bs.prod - odoVal cur bs - 1) := by wr_omega
      conv_lhs => rw [this]
      push_cast; ring
    sep_step -- loadSeqsP
    sep_apply (show Assn.block (pscrZ + stW0) stW0 = Assn.block (pscrZ + stW0) (bkStateWords tw W) from by rw [hstW_def])
    sep_step from ⟨tw, W, qB, qY, bufZ', B, Z, qs2, S2⟩ with hok -- stepP
    sep_apply (show Assn.block (pscrZ + stW0) (bkStateWords tw W) = Assn.block (pscrZ + stW0) stW0 from by rw [hstW_def])
    sep_step -- if ok == 1
    · have hhit : BufCheckZHit qB qY B Z S2 hZ bufZ' := by
        by_contra hno; have h0 := hok hZ; rw [ite_eq_right hno] at h0; wr_omega
      rcases hhit with ⟨qZ, hqZ_val, _, hjs_ok, hle_S2⟩
      have hhasZ : BKHasJoinZ B Z S2 hZ qB qY := by
        obtain ⟨seqZ, rfl⟩ := exists_seqZ_of_bufJoinSame hqB hqZ_val hjs_ok
        exact ⟨seqZ, hqZ_val, hjs_ok, hle_S2⟩
      have hbuf_len_stW : bufZ'.length = stW0 := by rw [hbufZ'_len, hstW_def]
      have hbs_len_m : bs.length = m * (2 * tw + 4) := by rw [hbs_len, ← hL0_def]
      sep_apply (Assn.list_le_block (a := pscrZ) hbuf_len_stW)
      sep_apply (Assn.list_le_block (a := pseqZ) hcur_len)
      sep_apply (Assn.list_le_block (a := pseqZ + SC0) hbs_len_m)
      sep_apply hsplit_scr.symm
      have hret1 : ∀ hZ : Z ⊆ B, 1 = if BKHasJoinZ B Z S2 hZ qB qY then 1 else 0 :=
        fun _ => (ite_eq_left hhasZ).symm
      sep_step -- return 1
      have hmul : (stepC : ℤ) ≤ ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left stepC hmeas_pos
      rw [hmore1]; simp only [↓reduceIte]
      zify at hTls_le hTodo_le; wr_linarith
    · have hmiss_cur : ¬ BufCheckZHit qB qY B Z S2 hZ bufZ' := by
        intro hh; have h1 := hok hZ; rw [ite_eq_left hh] at h1; wr_omega
      sep_step -- skip
      sep_step -- more := odoP
      subst more_1
      sep_step -- _r := 0
      · rw [hmore1, hcur_len']; simp only [↓reduceIte]; zify at hTls_le hTodo_le; wr_linarith
      · rw [BKCheckZInv_def]
        refine ⟨by split_ifs <;> wr_omega, hstep_spec.1, hbufZ'_len, hzt_next.1, hzt_next.2,
          hbufZ'_pres, fun h1 => ?_, fun h0 => ?_⟩
        · have htrue : (odoNextModel cur bs).1 = true := by
            cases h : (odoNextModel cur bs).1
            · rw [h] at h1; simp at h1
            · rfl
          rw [hstep_spec.2.2.1 htrue]; exact hcur_miss_step hmiss_cur
        · have hfalse : (odoNextModel cur bs).1 = false := by
            cases h : (odoNextModel cur bs).1
            · rfl
            · rw [h] at h0; simp at h0
          have hprod_eq := (hstep_spec.2.2.2 hfalse).2
          rintro ⟨seqZ, hqzB, hjs, hle2⟩
          have hodo_f : OdoValid (bkFlatSeqs seqZ) bs := by rw [← hbs_def]; exact (bkFlatSeqs_odoValid_and_load qB seqZ hqzB).1
          exact hcur_miss_step hmiss_cur seqZ hqzB (by rw [hprod_eq]; exact odoVal_lt_prod hodo_f) ⟨hjs, hle2⟩
  · rw [BKCheckZInv_def] at hinv
    rcases hinv with ⟨_, hinv_1, hinv_2, _, _, _, _, hinv_7⟩
    have hnot_Z : ¬ BKHasJoinZ B Z S2 hZ qB qY := hinv_7 rfl
    have hbuf_len_stW : bufZ.length = stW0 := by rw [hinv_2, hstW_def]
    have hcur_len_m : cur.length = m * (2 * tw + 4) := by rw [hinv_1.1, hbs_len, ← hL0_def]
    have hbs_len_m : bs.length = m * (2 * tw + 4) := by rw [hbs_len, ← hL0_def]
    sep_apply (Assn.list_le_block (a := pscrZ) hbuf_len_stW)
    sep_apply (Assn.list_le_block (a := pseqZ) hcur_len_m)
    sep_apply (Assn.list_le_block (a := pseqZ + SC0) hbs_len_m)
    sep_apply hsplit_scr.symm
    have hret0 : ∀ hZ : Z ⊆ B, 0 = if BKHasJoinZ B Z S2 hZ qB qY then 1 else 0 :=
      fun _ => (ite_eq_right hnot_Z).symm
    sep_step -- return 0
  · rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero]
    simp only [↓reduceIte, Nat.sub_zero]
    have hmul : (bs.prod : ℤ) * (stepC : ℤ) ≤
        ((((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 : ℕ) : ℤ) * (stepC : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right stepC hprod_le
    rw [h_2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    zify at hTfill_le hTsb_le; wr_linarith
  · rw [BKCheckZInv_def]
    refine ⟨by wr_omega, ⟨by simp [hbs_len], fun k hk => by simp [hbs_pos _ (List.getElem_mem (by rw [hbs_len]; simpa using hk))]⟩,
      encodeBKState_length tw W qB, encodeBKState_zeroTail tw W qB, encodeBKState_getD_zero tw W qB,
      fun _ _ _ _ => rfl,
      fun _ _ _ hlt => by rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero] at hlt; wr_omega,
      fun h0 => by wr_omega⟩

end BKCheckZ

end MinorDecomp.Dyn
