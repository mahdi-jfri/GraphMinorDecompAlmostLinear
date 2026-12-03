module

public import MinorDecomp.Dyn.WramBKCheckYZStep

/-!
# Word-RAM Outer Same-Trunk Join Search (`bkCheckYZ`)

Implements and verifies `bkCheckYZ` (`bkCheckYZ_meets`), the outer
1-`while`-loop existential search over `seqY` calling `bkCheckYZStep` for `bkAutomatonDet`
(`[Dyn2023, Lemma A.3]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKCheckYZ

/-- 1-`while`-loop existential search over `seqY` on `qB`'s trunk: returns `1` iff
`BKHasJoinYZ B Y Z S₁ S₂ hY hZ qB`. -/
wram_def bkCheckYZ (copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ)
    (pqB, tw, W, b, psubY, psubZ, pS1, len1, pS2, len2, pscrYZ) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  seqCap := M * (2 * tw + 4)
  pqY := pscrYZ
  pseqY := pqY + stW
  pseqYB := pseqY + seqCap
  pscrZ := pseqYB + seqCap
  _r := copySliceP(pqB, 0, pqY, 0, stW)
  m := mem[pqB]
  L := m * (2 * tw + 4)
  _r := fillP(pseqY, L, 0)
  _r := seqBoundsP(pseqYB, tw, m)
  more := 1
  while more {
    _r := loadSeqsP(pqY, pseqY, tw, W, m)
    ok := stepP(pqB, pqY, tw, W, b, psubY, psubZ, pS1, len1, pS2, len2, pscrZ)
    if ok == 1 { return 1 }
    more := odoP(pseqY, pseqYB, L)
    _r := 0
  }
  return 0
}

noncomputable def bkCheckYZSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × Finset ℕ × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ args =>
    ⨆ (pqB : ℕ) (psubY : ℕ) (psubZ : ℕ) (pS1 : ℕ) (pS2 : ℕ) (pscrYZ : ℕ),
      ⌜args = [pqB, tw, W, B.card, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrYZ] ∧
        Y ⊆ B ∧ Z ⊆ B ∧ qB.IsValid B.card ∧ BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2 ∧
        bkStateWords tw W + bkCheckYZScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrYZ (bkCheckYZScrWords tw W)
  post := fun ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ args r =>
    ⨆ (pqB : ℕ) (psubY : ℕ) (psubZ : ℕ) (pS1 : ℕ) (pS2 : ℕ) (pscrYZ : ℕ),
      ⌜args = [pqB, tw, W, B.card, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrYZ] ∧
        ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), r = if BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0⌝ *
        Assn.list pqB (encodeBKState tw W qB) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pscrYZ (bkCheckYZScrWords tw W)

private irreducible_def BKCheckYZInv {tw W : ℕ} (qB : BKState tw W) (B Y Z : Finset ℕ)
    (S1 S2 : Finset (BKState tw W)) (hY : Y ⊆ B) (hZ : Z ⊆ B) (bs : List ℕ)
    (more : ℕ) (cur bufY : List ℕ) : Prop :=
  more ≤ 1 ∧ OdoValid cur bs ∧ bufY.length = bkStateWords tw W ∧
  BufZeroTail bufY tw W ∧ bufY.getD 0 0 = qB.1.1 ∧
  (∀ i < qB.1.1, ∀ r < W + 2,
    bufY.getD (1 + i * bkNodeWords tw W + r) 0 =
      (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0) ∧
  (more = 1 → ∀ (seqY : Fin qB.1.1 → BKTypicalSeq tw)
    (hqyB : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ : BKState tw W) B.card),
      odoVal (bkFlatSeqs seqY) bs < odoVal cur bs →
      ¬ ((∃ q₁ ∈ S1, BKCharLe q₁
            (projectChar tw W false (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ : BKState tw W) B Y hY hqyB)) ∧
        BKHasJoinZ B Z S2 hZ qB ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩)) ∧
  (more = 0 → ¬ BKHasJoinYZ B Y Z S1 S2 hY hZ qB)

private lemma exists_seqY_of_hasJoinZ {tw W : ℕ} {B Z : Finset ℕ} {S2 : Finset (BKState tw W)}
    {hZ : Z ⊆ B} {qB qY : BKState tw W} (hqB : qB.IsValid B.card)
    (hhasZ : BKHasJoinZ B Z S2 hZ qB qY) :
    ∃ (seqY : Fin qB.1.1 → BKTypicalSeq tw),
      qY = ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ := by
  rcases hhasZ with ⟨seqZ, _, hjs, _⟩
  let qzB : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
  have hcard := bkState_alpha_card_le_of_isValid hqB
  rcases (bufJoinSame_encodeBKState_iff qY qzB qB hcard).mp hjs with ⟨hY_eq, _, hpY, haY, _, _, _⟩
  rcases qY with ⟨mY, rY⟩
  have hmY : mY = qB.1 := hY_eq
  subst hmY
  rcases rY with ⟨pY, aY, sY⟩
  refine ⟨sY, ?_⟩
  have hp : pY = qB.2.parent := funext fun i => by simpa using hpY i
  have ha : aY = qB.2.alpha := funext fun i => by simpa using haY i
  subst hp; subst ha; rfl

set_option maxHeartbeats 800000 in
theorem bkCheckYZ_meets {ws : ℕ} {prog : Program}
    {f copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ}
    {Tcs Tfill Todo : ℕ → ℕ} {Tsb Tls : ℕ → ℕ → ℕ} {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckYZ copySliceP fillP seqBoundsP loadSeqsP stepP odoP))
    (hcs : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcs x.2.2.2.2))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hsb : Meets ws prog seqBoundsP ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ => Tsb tw m))
    (hls : Meets ws prog loadSeqsP ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ => Tls tw m))
    (hstep : Meets ws prog stepP ((bkCheckYZStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, qs1, _, qs2, _⟩ _ =>
      Tstep tw W B.card qs1.length qs2.length))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b)
    (hsb_mono : ∀ tw m1 m2, m1 ≤ m2 → Tsb tw m1 ≤ Tsb tw m2)
    (hls_mono : ∀ tw m1 m2, m1 ≤ m2 → Tls tw m1 ≤ Tls tw m2)
    (hodo_mono : ∀ a b, a ≤ b → Todo a ≤ Todo b) :
    Meets ws prog f ((bkCheckYZSpec ws).withCost fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ _ =>
      let M := bkMaxNodes W
      let Lmax := M * (2 * tw + 4)
      let Pmax := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
      let step := Tls tw M + Tstep tw W B.card qs1.length qs2.length + Todo Lmax + 120
      Tcs (bkStateWords tw W) + Tfill Lmax + Tsb tw M + Pmax * step + 180) := by
  sep_enter ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ with hY hZ hqB hrep1 hrep2 hws
  sep_apply (show Assn.block pscrYZ (bkCheckYZScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkCheckYZScrWords tw W⌝ * Assn.list pscrYZ initS from rfl)
  sep_words
  have hscr_pos : 0 < bkCheckYZScrWords tw W := by unfold bkCheckYZScrWords bkStateWords; wr_omega
  have hscr_end : pscrYZ + bkCheckYZScrWords tw W ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by rw [h]; exact hscr_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pscrYZ) h)
  let M0 := bkMaxNodes W
  have hM0_def : bkMaxNodes W = M0 := rfl
  generalize hstW_def : bkStateWords tw W = stW0
  generalize hSC_def : M0 * (2 * tw + 4) = SC0
  wr_set m := qB.1.1
  have hmM : m ≤ M0 := by rw [← hM0_def]; exact Nat.lt_succ_iff.mp qB.1.2
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hscr_sum : bkCheckYZScrWords tw W = stW0 + SC0 + SC0 + bkCheckZScrWords tw W := by
    unfold bkCheckYZScrWords; rw [hstW_def, hM0_def]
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
  have hz_pos : 0 < bkCheckZScrWords tw W := by unfold bkCheckZScrWords bkStateWords; wr_omega
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step; rw [hSC_def] at hseqCap; subst seqCap
  sep_step -- pqY := pscrYZ
  sep_step -- pseqY := pqY + stW0
  sep_step -- pseqYB := pseqY + SC0
  sep_step -- pscrZ := pseqYB + SC0
  have hL_le_SC : m * (2 * tw + 4) ≤ SC0 := by rw [← hSC_def]; exact Nat.mul_le_mul_right _ hmM
  have hsplit_scr : Assn.block pscrYZ (bkCheckYZScrWords tw W) =
      Assn.block pscrYZ stW0 *
      Assn.block (pscrYZ + stW0) (m * (2 * tw + 4)) * Assn.block (pscrYZ + stW0 + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)) *
      Assn.block pseqYB (m * (2 * tw + 4)) * Assn.block (pseqYB + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)) *
      Assn.block (pseqYB + SC0) (bkCheckZScrWords tw W) := by
    have htot : bkCheckYZScrWords tw W = stW0 + (SC0 + (SC0 + bkCheckZScrWords tw W)) := by wr_omega
    rw [htot]; repeat rw [Assn.block_add]
    rw [← hpseqYB]
    rw [block_prefix_split (pscrYZ + stW0) (m * (2 * tw + 4)) SC0 hL_le_SC,
      block_prefix_split pseqYB (m * (2 * tw + 4)) SC0 hL_le_SC]
    ac_rfl
  sep_apply hsplit_scr
  sep_apply (show Assn.block pscrYZ stW0 =
    ⨆ initY : List ℕ, ⌜initY.length = stW0⌝ * Assn.list pscrYZ initY from rfl)
  have hqB_len : (encodeBKState tw W qB).length = stW0 := by rw [← hstW_def]; exact encodeBKState_length tw W qB
  sep_step -- copySliceP
  have hcopied : initY.take 0 ++ (((encodeBKState tw W qB).drop 0).take stW0 ++ initY.drop (0 + stW0)) =
      encodeBKState tw W qB := by
    simp [List.take_of_length_le (le_of_eq hqB_len), List.drop_eq_nil_of_le (le_of_eq h_1)]
  sep_apply (show Assn.list pscrYZ (initY.take 0 ++ (((encodeBKState tw W qB).drop 0).take stW0 ++ initY.drop (0 + stW0))) =
      Assn.list pscrYZ (encodeBKState tw W qB) from by rw [hcopied])
  have hqB_pos : 0 < (encodeBKState tw W qB).length := by rw [encodeBKState_length]; unfold bkStateWords; wr_omega
  have hqB_0 : (encodeBKState tw W qB)[0]'hqB_pos = m := encodeBKState_getElem_zero tw W qB
  sep_step -- m := mem[pqB]
  rw [hqB_0] at hm_1; subst m_1
  generalize hL0_def : m * (2 * tw + 4) = L0
  have hL0_le_SC : L0 ≤ SC0 := by rw [← hL0_def]; exact hL_le_SC
  have hL0_lt : L0 < 2 ^ ws := by wr_omega
  sep_step; rw [hL0_def] at hL; subst L
  sep_apply (show Assn.block (pscrYZ + stW0) (m * (2 * tw + 4)) =
    ⨆ initSeq : List ℕ, ⌜initSeq.length = L0⌝ * Assn.list (pscrYZ + stW0) initSeq from by rw [hL0_def]; rfl)
  sep_step -- fillP
  sep_apply (show Assn.list (pscrYZ + stW0) (List.replicate initSeq.length 0) =
    Assn.list (pscrYZ + stW0) (List.replicate L0 0) from by rw [h_2])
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
  generalize hstepC_def : Tls tw M0 + Tstep tw W B.card qs1.length qs2.length + Todo SC0 + 120 = stepC
  have hTls_le : Tls tw m ≤ Tls tw M0 := hls_mono tw m M0 hmM
  have hTsb_le : Tsb tw m ≤ Tsb tw M0 := hsb_mono tw m M0 hmM
  have hTfill_le : Tfill L0 ≤ Tfill SC0 := hfill_mono L0 SC0 hL0_le_SC
  have hTodo_le : Todo L0 ≤ Todo SC0 := hodo_mono L0 SC0 hL0_le_SC
  have hws_z : bkStateWords tw W + bkCheckZScrWords tw W + 64 < 2 ^ ws := by
    unfold bkCheckYZScrWords at hws; wr_omega
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pqB, tw, W, B.card, psubY, psubZ, pS1, qs1.length, pS2, qs2.length, pscrYZ,
        M0, stW0, SC0, pscrYZ, pscrYZ + stW0, pseqYB, pseqYB + SC0,
        st.2.2.2.1, m, L0, st.1, st.2.2.2.2],
      BKCheckYZInv qB B Y Z S1 S2 hY hZ bs st.1 st.2.1 st.2.2.1,
      (if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0) * stepC + 12,
      [Assn.list pqB (encodeBKState tw W qB),
       Assn.list psubY (subIndicator W B Y),
       Assn.list psubZ (subIndicator W B Z),
       Assn.list pS1 (encodeBKStateList tw W qs1),
       Assn.list pS2 (encodeBKStateList tw W qs2),
       Assn.list pscrYZ st.2.2.1,
       Assn.list (pscrYZ + stW0) st.2.1,
       Assn.block (pscrYZ + stW0 + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)),
       Assn.list pseqYB bs,
       Assn.block (pseqYB + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)),
       Assn.block (pseqYB + SC0) (bkCheckZScrWords tw W)]⟩ : SInv))
    (fun st => if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0)
    from (1, List.replicate L0 0, encodeBKState tw W qB, 0, 0)
    with ⟨more, cur, bufY, r0, ok0⟩
  · rw [BKCheckYZInv_def] at hinv
    rcases hinv with ⟨hinv_0, hinv_1, hinv_2, hinv_3, hinv_4, hinv_5, hinv_6, hinv_7⟩
    have hmore1 : more = 1 := by wr_omega
    have hcur_len : cur.length = m * (2 * tw + 4) := by rw [hinv_1.1, hbs_len, ← hL0_def]
    have hval_lt : odoVal cur bs < bs.prod := odoVal_lt_prod hinv_1
    have hmeas_pos : 0 < bs.prod - odoVal cur bs := by wr_omega
    have hzt_next := bkLoadSeqsLoop_zeroTail hinv_3 hinv_4 (Nat.lt_succ_iff.mp qB.1.2) hcur_len
    wr_set bufY' := bkLoadSeqsLoop bufY cur tw W m
    have hzt_next1 : BufZeroTail bufY' tw W := hzt_next.1
    have hbufY'_len : bufY'.length = bkStateWords tw W := hzt_next.1.1
    have hbufY'_m_le : bufY'.getD 0 0 ≤ bkMaxNodes W := by rw [hzt_next.2]; exact Nat.lt_succ_iff.mp qB.1.2
    have hbufY'_pres : ∀ i < m, ∀ r < W + 2,
        bufY'.getD (1 + i * bkNodeWords tw W + r) 0 =
          (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0 := fun i hi r hr => by
      rw [bkLoadSeqsLoop_pres_prefix hinv_2 (Nat.lt_succ_iff.mp qB.1.2) hcur_len i hi r hr]
      exact hinv_5 i hi r hr
    have hbufY'_eq_of_flat : ∀ (seqY : Fin m → BKTypicalSeq tw),
        cur = bkFlatSeqs seqY →
        BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ : BKState tw W) B.card →
        bufY' = encodeBKState tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ :=
      fun seqY hcur_f hqyB => bkLoadSeqsLoop_eq_encode_of_flat hinv_3 hinv_4 hinv_5 hcur_len seqY hcur_f hqyB
    have hcur_miss_step : (¬ BufCheckYZHit qB B Y Z S1 S2 hY hZ bufY') →
        ∀ (seqY : Fin m → BKTypicalSeq tw)
          (hqyB : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ : BKState tw W) B.card),
          odoVal (bkFlatSeqs seqY) bs < odoVal cur bs + 1 →
          ¬ ((∃ q₁ ∈ S1, BKCharLe q₁
                (projectChar tw W false (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ : BKState tw W) B Y hY hqyB)) ∧
            BKHasJoinZ B Z S2 hZ qB ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩) := by
      intro hmiss_cur seqY hqyB hlt_succ ⟨hle, hhasZ⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt_succ) with hlt' | heq_v
      · exact hinv_6 hmore1 seqY hqyB hlt' ⟨hle, hhasZ⟩
      · have hodo_f : OdoValid (bkFlatSeqs seqY) bs := by
          rw [← hbs_def]; exact (bkFlatSeqs_odoValid_and_load qB seqY hqyB).1
        have hcur_f : cur = bkFlatSeqs seqY := (odoVal_injective hodo_f hinv_1 heq_v).symm
        exact hmiss_cur ⟨⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩, hqyB, hbufY'_eq_of_flat seqY hcur_f hqyB, hle, hhasZ⟩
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
    have hsc : (stepC : ℤ) = Tls tw M0 + Tstep tw W B.card qs1.length qs2.length + Todo SC0 + 120 := by
      rw [← hstepC_def]; push_cast; ring
    have hstep_mul : ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) =
        (stepC : ℤ) + ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by
      have : bs.prod - odoVal cur bs = 1 + (bs.prod - odoVal cur bs - 1) := by wr_omega
      conv_lhs => rw [this]
      push_cast; ring
    sep_step -- loadSeqsP
    sep_step from ⟨tw, W, qB, bufY', B, Y, Z, qs1, S1, qs2, S2⟩ with hok -- stepP
    sep_step -- if ok == 1
    · have hhit : BufCheckYZHit qB B Y Z S1 S2 hY hZ bufY' := by
        by_contra hno; have h0 := hok hY hZ; rw [ite_eq_right hno] at h0; wr_omega
      rcases hhit with ⟨qY, hqY_val, _, hle_S1, hhasZ⟩
      have hhasYZ : BKHasJoinYZ B Y Z S1 S2 hY hZ qB := by
        obtain ⟨seqY, rfl⟩ := exists_seqY_of_hasJoinZ hqB hhasZ
        exact ⟨seqY, hqY_val, hle_S1, hhasZ⟩
      have hbuf_len_stW : bufY'.length = stW0 := by rw [hbufY'_len, hstW_def]
      have hbs_len_m : bs.length = m * (2 * tw + 4) := by rw [hbs_len, ← hL0_def]
      sep_apply (Assn.list_le_block (a := pscrYZ) hbuf_len_stW)
      sep_apply (Assn.list_le_block (a := pscrYZ + stW0) hcur_len)
      sep_apply (Assn.list_le_block (a := pseqYB) hbs_len_m)
      sep_apply hsplit_scr.symm
      have hret1 : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), 1 = if BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0 :=
        fun _ _ => (ite_eq_left hhasYZ).symm
      sep_step -- return 1
      have hmul : (stepC : ℤ) ≤ ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left stepC hmeas_pos
      rw [hmore1]; simp only [↓reduceIte]
      zify at hTls_le hTodo_le; wr_linarith
    · have hmiss_cur : ¬ BufCheckYZHit qB B Y Z S1 S2 hY hZ bufY' := by
        intro hh; have h1 := hok hY hZ; rw [ite_eq_left hh] at h1; wr_omega
      sep_step -- skip
      sep_step -- more := odoP
      subst more_1
      sep_step -- _r := 0
      · rw [hmore1, hcur_len']; simp only [↓reduceIte]; zify at hTls_le hTodo_le; wr_linarith
      · rw [BKCheckYZInv_def]
        refine ⟨by split_ifs <;> wr_omega, hstep_spec.1, hbufY'_len, hzt_next.1, hzt_next.2,
          hbufY'_pres, fun h1 => ?_, fun h0 => ?_⟩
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
          rintro ⟨seqY, hqyB, hle1, hhasZ⟩
          have hodo_f : OdoValid (bkFlatSeqs seqY) bs := by rw [← hbs_def]; exact (bkFlatSeqs_odoValid_and_load qB seqY hqyB).1
          exact hcur_miss_step hmiss_cur seqY hqyB (by rw [hprod_eq]; exact odoVal_lt_prod hodo_f) ⟨hle1, hhasZ⟩
  · rw [BKCheckYZInv_def] at hinv
    rcases hinv with ⟨_, hinv_1, hinv_2, _, _, _, _, hinv_7⟩
    have hnot_YZ : ¬ BKHasJoinYZ B Y Z S1 S2 hY hZ qB := hinv_7 rfl
    have hbuf_len_stW : bufY.length = stW0 := by rw [hinv_2, hstW_def]
    have hcur_len_m : cur.length = m * (2 * tw + 4) := by rw [hinv_1.1, hbs_len, ← hL0_def]
    have hbs_len_m : bs.length = m * (2 * tw + 4) := by rw [hbs_len, ← hL0_def]
    sep_apply (Assn.list_le_block (a := pscrYZ) hbuf_len_stW)
    sep_apply (Assn.list_le_block (a := pscrYZ + stW0) hcur_len_m)
    sep_apply (Assn.list_le_block (a := pseqYB) hbs_len_m)
    sep_apply hsplit_scr.symm
    have hret0 : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), 0 = if BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0 :=
      fun _ _ => (ite_eq_right hnot_YZ).symm
    sep_step -- return 0
  · rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero]
    simp only [↓reduceIte, Nat.sub_zero]
    have hmul : (bs.prod : ℤ) * (stepC : ℤ) ≤
        ((((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 : ℕ) : ℤ) * (stepC : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right stepC hprod_le
    rw [h_2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    zify at hTfill_le hTsb_le; wr_linarith
  · rw [BKCheckYZInv_def]
    refine ⟨by wr_omega, ⟨by simp [hbs_len], fun k hk => by simp [hbs_pos _ (List.getElem_mem (by rw [hbs_len]; simpa using hk))]⟩,
      encodeBKState_length tw W qB, encodeBKState_zeroTail tw W qB, encodeBKState_getD_zero tw W qB,
      fun _ _ _ _ => rfl,
      fun _ _ _ hlt => by rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero] at hlt; wr_omega,
      fun h0 => by wr_omega⟩

end BKCheckYZ

end MinorDecomp.Dyn
