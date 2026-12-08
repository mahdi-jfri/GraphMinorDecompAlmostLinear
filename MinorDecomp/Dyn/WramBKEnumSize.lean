module

public import MinorDecomp.Dyn.WramBKEnumStep
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Fixed-Size Candidate Enumerator (`bkEnumSize`) for `bkAutomatonDet`

Implements and verifies `bkEnumSize` (`bkEnumSize_meets`), the mixed-radix
odometer over all active `m`-node encodings for `bkAutomatonDet tw W` (`[Dyn2023, Lemma A.3]`),
delegating each candidate check/projection/insertion to `bkEnumStep`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKEnumSize

private lemma assn_bkBufOfActive_split {tw W m : ℕ} {cur : List ℕ} (p : ℕ)
    (hcur : cur.length = m * bkNodeWords tw W) :
    Assn.list p (bkBufOfActive tw W m cur) =
      Assn.list p [m] * Assn.list (p + 1) cur *
      Assn.list (p + 1 + m * bkNodeWords tw W)
        (List.replicate ((bkMaxNodes W - m) * bkNodeWords tw W) 0) := by
  unfold bkBufOfActive
  rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, hcur, Nat.add_assoc]

private lemma bkBufOfActive_zero_active {tw W m : ℕ} (hmM : m ≤ bkMaxNodes W) :
    bkBufOfActive tw W m (List.replicate (m * bkNodeWords tw W) 0) =
      m :: List.replicate (bkMaxNodes W * bkNodeWords tw W) 0 := by
  unfold bkBufOfActive
  rw [List.append_assoc, ← List.replicate_add]
  simp only [List.cons_append, List.nil_append]
  congr 1; congr 1
  rw [← Nat.add_mul, Nat.add_sub_cancel' hmM]

/-- 1-`while`-loop odometer enumerator over all `m`-node encodings `bkBufOfActive tw W m cur`:
delegates each candidate to `enumStepP` (`bkEnumStep`) and advances the mixed-radix odometer. -/
wram_def bkEnumSize (fillP odoBoundsP enumStepP odoP : ℕ)
    (arity, tw, W, b, m, padj, psubX, psubY, psubZ, pS1, len1, pS2, len2, pOut, lenOut, pscrEval) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stride := W + 2 * tw + 6
  cap := M * stride
  stW := 1 + cap
  pqB := pscrEval
  pbounds := pqB + stW
  pscrYZ := pbounds + cap
  pqProj := pscrYZ
  pwork := pqProj + stW
  _r := fillP(pqB, stW, 0)
  mem[pqB] := m
  _r := odoBoundsP(pbounds, tw, W, b, m)
  L := m * stride
  pact := pqB + 1
  more := 1
  while more {
    lenOut := enumStepP(arity, pqB, tw, W, b, padj, psubX, psubY, psubZ, pS1, len1, pS2, len2, pOut, lenOut, pscrYZ, pqProj, pwork)
    more := odoP(pact, pbounds, L)
    _r := 0
  }
  return lenOut
}

noncomputable def bkEnumSizeSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, ℕ × ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × ℕ) where
  pre := fun ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, qsIn, capOut⟩ args =>
    ⨆ (padj : ℕ) (psubX : ℕ) (psubY : ℕ) (psubZ : ℕ)
      (pS1 : ℕ) (pS2 : ℕ) (pOut : ℕ) (pscrEval : ℕ),
      ⌜args = [arity, tw, W, B.card, m, padj, psubX, psubY, psubZ,
          pS1, qs1.length, pS2, qs2.length, pOut, qsIn.length, pscrEval] ∧
        m ≤ bkMaxNodes W ∧ B.card ≤ W + 1 ∧ X ⊆ B ∧ Y ⊆ B ∧ Z ⊆ B ∧
        BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2 ∧
        (∀ (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B),
          BKStateSetRep qsIn (bkTargetSetLt arity B X Y Z J S1 S2 hX hY hZ m)) ∧
        bkMaxStates tw W ≤ capOut ∧
        capOut * bkStateWords tw W + bkEvalScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubX (subIndicator W B X) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.list pOut (encodeBKStateList tw W qsIn) *
        Assn.block (pOut + qsIn.length * bkStateWords tw W) ((capOut - qsIn.length) * bkStateWords tw W) *
        Assn.block pscrEval (bkEvalScrWords tw W)
  post := fun ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, qsIn, capOut⟩ args lenOut =>
    ⨆ (padj : ℕ) (psubX : ℕ) (psubY : ℕ) (psubZ : ℕ)
      (pS1 : ℕ) (pS2 : ℕ) (pOut : ℕ) (pscrEval : ℕ) (qsOut : List (BKState tw W)),
      ⌜args = [arity, tw, W, B.card, m, padj, psubX, psubY, psubZ,
          pS1, qs1.length, pS2, qs2.length, pOut, qsIn.length, pscrEval] ∧
        lenOut = qsOut.length ∧
        (∀ (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B),
          BKStateSetRep qsOut (bkTargetSetLt arity B X Y Z J S1 S2 hX hY hZ (m + 1)))⌝ *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubX (subIndicator W B X) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.list pOut (encodeBKStateList tw W qsOut) *
        Assn.block (pOut + qsOut.length * bkStateWords tw W) ((capOut - qsOut.length) * bkStateWords tw W) *
        Assn.block pscrEval (bkEvalScrWords tw W)

private irreducible_def BKEnumSizeInv {tw W : ℕ} (arity m : ℕ)
    (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ)) (S1 S2 : Finset (BKState tw W))
    (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) (bs : List ℕ)
    (more : ℕ) (cur : List ℕ) (qsOut : List (BKState tw W)) : Prop :=
  more ≤ 1 ∧ OdoValid cur bs ∧
  (more = 1 → BKStateSetRep qsOut (bkTargetSetStep arity B X Y Z J S1 S2 hX hY hZ m (odoVal cur bs))) ∧
  (more = 0 → BKStateSetRep qsOut (bkTargetSetLt arity B X Y Z J S1 S2 hX hY hZ (m + 1)))

/-- Total cost upper bound of `bkEnumSize` (single-exponential in `poly(tw, W)`). -/
def bkEnumSizeCost (tw W b len1 len2 : ℕ) : ℕ :=
  let M := bkMaxNodes W
  let P := ((M + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
  P * bkEnumStepCost tw W b len1 len2

/-- Total cost upper bound of `bkEval` (`(bkMaxNodes W + 1) * bkEnumSizeCost`). -/
def bkEvalCost (tw W b len1 len2 : ℕ) : ℕ :=
  (bkMaxNodes W + 1) * bkEnumSizeCost tw W b len1 len2

set_option maxHeartbeats 1200000 in
theorem bkEnumSize_meets {ws : ℕ} {prog : Program}
    {f fillP odoBoundsP enumStepP odoP : ℕ}
    {Tfill Todo : ℕ → ℕ} {Tob : ℕ → ℕ → ℕ → ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkEnumSize fillP odoBoundsP enumStepP odoP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hob : Meets ws prog odoBoundsP ((bkFillOdoBoundsSpec ws).withCost fun (tw, W, _, m) _ => Tob tw W m))
    (hstep : Meets ws prog enumStepP ((bkEnumStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _, _⟩ _ =>
      Tstep tw W B.card qs1.length qs2.length))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hob_mono : ∀ tw W m1 m2, m1 ≤ m2 → Tob tw W m1 ≤ Tob tw W m2)
    (hodo_mono : ∀ a b, a ≤ b → Todo a ≤ Todo b) :
    Meets ws prog f ((bkEnumSizeSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _⟩ _ =>
      let M := bkMaxNodes W
      let cap := M * bkNodeWords tw W
      let Pmax := ((M + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
      let step := Tstep tw W B.card qs1.length qs2.length + Todo cap + 100
      Tfill (bkStateWords tw W) + Tob tw W M + Pmax * step + 180) := by
  sep_enter ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, qsIn, capOut⟩ with
    hmM hbW hX hY hZ hrep1 hrep2 hrepIn hcapOut hws
  sep_apply (show Assn.block pscrEval (bkEvalScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkEvalScrWords tw W⌝ * Assn.list pscrEval initS from rfl)
  sep_words
  have hscr_pos : 0 < bkEvalScrWords tw W := by unfold bkEvalScrWords bkStateWords; wr_omega
  have hscr_end : pscrEval + bkEvalScrWords tw W ≤ 2 ^ ws := by
    have := hwords_8 (List.ne_nil_of_length_pos (by rw [h]; exact hscr_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pscrEval) h)
  let M0 := bkMaxNodes W
  have hM0_def : bkMaxNodes W = M0 := rfl
  generalize hstr_def : bkNodeWords tw W = str0
  generalize hcap_def : M0 * str0 = cap0
  generalize hstW_def : bkStateWords tw W = stW0
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstr_eq : W + 2 * tw + 6 = str0 := by rw [← hstr_def]; unfold bkNodeWords; wr_omega
  have hstW_eq : 1 + cap0 = stW0 := by rw [← hstW_def, ← hcap_def, ← hstr_def, ← hM0_def]; unfold bkStateWords; wr_omega
  have hscr_sum : bkEvalScrWords tw W = stW0 + cap0 + bkCheckYZScrWords tw W := by
    unfold bkEvalScrWords; rw [hM0_def, hstr_def, hcap_def, hstW_def]
  have hcap_out_pos : 1 ≤ capOut := le_trans (bkMaxStates_pos tw W) hcapOut
  have hstW_le_cap : stW0 ≤ capOut * stW0 := Nat.le_mul_of_pos_left stW0 hcap_out_pos
  have hstW_lt : stW0 < 2 ^ ws := by rw [← hstW_def] at hstW_le_cap; wr_omega
  have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_omega
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hstr_lt : str0 < 2 ^ ws := by rw [← hstr_def]; exact bkNodeWords_lt_of_stateWords (by wr_omega)
  have hcap_lt : cap0 < 2 ^ ws := by wr_omega
  have hyz_ge : stW0 + bkWorkScrWords tw W ≤ bkCheckYZScrWords tw W := by
    unfold bkCheckYZScrWords bkCheckZScrWords; rw [hstW_def]; wr_omega
  have hwk_pos : 0 < bkWorkScrWords tw W := by unfold bkWorkScrWords bkValidScrWords; wr_omega
  have hws_ob : bkStateWords tw W + 16 < 2 ^ ws := by wr_omega
  have hpbounds_lt : pscrEval + stW0 < 2 ^ ws := by wr_omega
  have hpact_lt : pscrEval + 1 < 2 ^ ws := by wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstr_eq] at hstride; subst stride
  sep_step -- cap := M0 * str0
  rw [hcap_def]
  sep_step -- stW := 1 + cap0
  rw [hstW_eq]
  sep_step -- pqB := pscrEval
  sep_step -- pbounds := pqB + stW
  sep_step; subst pscrYZ -- pscrYZ := pbounds + cap
  sep_step; subst pqProj -- pqProj := pscrYZ
  sep_step; subst pwork -- pwork := pqProj + stW
  have hL_le_cap : m * str0 ≤ cap0 := by rw [← hcap_def]; exact Nat.mul_le_mul_right str0 hmM
  have hsplit_scr : Assn.block pscrEval (bkEvalScrWords tw W) =
      Assn.block pscrEval stW0 *
      Assn.block (pscrEval + stW0) (m * str0) *
      Assn.block (pscrEval + stW0 + m * str0) (cap0 - m * str0) *
      Assn.block (pscrEval + stW0 + cap0) (bkCheckYZScrWords tw W) := by
    rw [hscr_sum, Assn.block_add, Assn.block_add, block_prefix_split (pscrEval + stW0) (m * str0) cap0 hL_le_cap]
    ac_rfl
  sep_apply hsplit_scr
  sep_apply (show Assn.block pscrEval stW0 =
    ⨆ initB : List ℕ, ⌜initB.length = stW0⌝ * Assn.list pscrEval initB from rfl)
  sep_step -- fillP(pqB, stW, 0)
  have hrep_stW : List.replicate initB.length 0 = 0 :: List.replicate cap0 0 := by
    rw [h_1, ← hstW_eq, Nat.add_comm 1 cap0, List.replicate_succ]
  sep_apply (show Assn.list pscrEval (List.replicate initB.length 0) =
      Assn.list pscrEval (0 :: List.replicate cap0 0) from by rw [hrep_stW])
  sep_step -- mem[pqB] := m
  have hset0 : (0 :: List.replicate cap0 0).set 0 m =
      bkBufOfActive tw W m (List.replicate (m * str0) 0) := by
    simp only [List.set_cons_zero]
    rw [← hcap_def, ← hM0_def, ← hstr_def, bkBufOfActive_zero_active hmM]
  sep_apply (show Assn.list pscrEval ((0 :: List.replicate cap0 0).set 0 m) =
      Assn.list pscrEval (bkBufOfActive tw W m (List.replicate (m * str0) 0)) from by rw [hset0])
  have hob_ws : m * bkNodeWords tw W + bkNodeWords tw W + 16 < 2 ^ ws := by
    rw [hstr_def]; have : str0 ≤ cap0 := by
      rw [← hcap_def]; exact Nat.le_mul_of_pos_left str0 (by rw [← hM0_def]; unfold bkMaxNodes; positivity)
    wr_omega
  sep_apply (show Assn.block (pscrEval + stW0) (m * str0) =
    Assn.block (pscrEval + stW0) (m * bkNodeWords tw W) from by rw [hstr_def])
  sep_step -- odoBoundsP
  generalize hL0_def : m * str0 = L0
  have hL0_le_cap : L0 ≤ cap0 := by rw [← hL0_def]; exact hL_le_cap
  have hL0_lt : L0 < 2 ^ ws := by wr_omega
  sep_step -- L := m * str0
  rw [hL0_def]
  sep_step -- pact := pqB + 1
  sep_step -- more := 1
  generalize hbs_def : bkOdoBounds tw W B.card m = bs
  have hbs_len : bs.length = L0 := by rw [← hbs_def, ← hL0_def, ← hstr_def]; exact bkOdoBounds_length tw W B.card m
  have hbs_pos : ∀ x ∈ bs, 0 < x := by rw [← hbs_def]; exact bkOdoBounds_pos tw W B.card m
  have hprod_pos : 0 < bs.prod := odoProd_pos hbs_pos
  have hprod_le : bs.prod ≤ ((M0 + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 := by
    rw [← hbs_def]
    calc (bkOdoBounds tw W B.card m).prod
        ≤ ((m + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ m := bkOdoBounds_prod_le tw W B.card m
      _ ≤ ((M0 + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ m :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega)))) m
      _ ≤ ((M0 + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 :=
          Nat.pow_le_pow_right (by positivity) hmM
  generalize hstepC_def : Tstep tw W B.card qs1.length qs2.length + Todo cap0 + 100 = stepC
  have hTob_le : Tob tw W m ≤ Tob tw W M0 := hob_mono tw W m M0 hmM
  have hTodo_le : Todo L0 ≤ Todo cap0 := hodo_mono L0 cap0 hL0_le_cap
  have hrepIn' := hrepIn hX hY hZ
  sep_while (fun st : ℕ × List ℕ × List (BKState tw W) × ℕ =>
    (⟨[arity, tw, W, B.card, m, padj, psubX, psubY, psubZ, pS1, qs1.length, pS2, qs2.length,
        pOut, st.2.2.1.length, pscrEval, M0, str0, cap0, stW0, pscrEval, pscrEval + stW0,
        pscrEval + stW0 + cap0, pscrEval + stW0 + cap0, pscrEval + stW0 + cap0 + stW0,
        st.2.2.2, L0, pscrEval + 1, st.1],
      BKEnumSizeInv arity m B X Y Z J S1 S2 hX hY hZ bs st.1 st.2.1 st.2.2.1,
      (if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0) * stepC + 12,
      [Assn.list padj (encodeBndAdj B J),
       Assn.list psubX (subIndicator W B X),
       Assn.list psubY (subIndicator W B Y),
       Assn.list psubZ (subIndicator W B Z),
       Assn.list pS1 (encodeBKStateList tw W qs1),
       Assn.list pS2 (encodeBKStateList tw W qs2),
       Assn.list pOut (encodeBKStateList tw W st.2.2.1),
       Assn.block (pOut + st.2.2.1.length * stW0) ((capOut - st.2.2.1.length) * stW0),
       Assn.list pscrEval (bkBufOfActive tw W m st.2.1),
       Assn.list (pscrEval + stW0) bs,
       Assn.block (pscrEval + stW0 + m * str0) (cap0 - m * str0),
       Assn.block (pscrEval + stW0 + cap0) (bkCheckYZScrWords tw W)]⟩ : SInv))
    (fun st => if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0)
    from (1, List.replicate L0 0, qsIn, 0)
    with ⟨more, cur, qsOut, r0⟩
  · rw [BKEnumSizeInv_def] at hinv
    rcases hinv with ⟨hinv_0, hinv_1, hinv_2, _⟩
    have hmore1 : more = 1 := by wr_omega
    have hrepCur := hinv_2 hmore1
    have hcur_len_L0 : cur.length = L0 := by rw [hinv_1.1, hbs_len]
    have hcur_len_m : cur.length = m * bkNodeWords tw W := by rw [hcur_len_L0, ← hL0_def, ← hstr_def]
    have hval_lt : odoVal cur bs < bs.prod := odoVal_lt_prod hinv_1
    have hstep_spec := odoNextModel_spec hinv_1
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
    have hsc : (stepC : ℤ) = Tstep tw W B.card qs1.length qs2.length + Todo cap0 + 100 := by
      rw [← hstepC_def]; push_cast; ring
    have hstep_mul : ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) =
        (stepC : ℤ) + ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by
      have : bs.prod - odoVal cur bs = 1 + (bs.prod - odoVal cur bs - 1) := by wr_omega
      conv_lhs => rw [this]
      push_cast; ring
    have hnext_len : (odoNextModel cur bs).2.length = m * bkNodeWords tw W := by
      rw [hstep_spec.1.1, hbs_len, ← hL0_def, ← hstr_def]
    have hcur_val_ob : OdoValid cur (bkOdoBounds tw W B.card m) := by rwa [hbs_def]
    have hrepCur_all : ∀ (hX' : X ⊆ B) (hY' : Y ⊆ B) (hZ' : Z ⊆ B),
        BKStateSetRep qsOut (bkTargetSetStep arity B X Y Z J S1 S2 hX' hY' hZ' m
          (odoVal cur (bkOdoBounds tw W B.card m))) := fun _ _ _ => by rwa [hbs_def]
    sep_apply (show Assn.block (pOut + qsOut.length * stW0) ((capOut - qsOut.length) * stW0) =
      Assn.block (pOut + qsOut.length * bkStateWords tw W) ((capOut - qsOut.length) * bkStateWords tw W) from by rw [hstW_def])
    sep_step from ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, cur, qsOut, capOut⟩ with _ hrepNext -- enumStepP
    sep_apply (show Assn.block (pOut + qsNext.length * bkStateWords tw W) ((capOut - qsNext.length) * bkStateWords tw W) =
      Assn.block (pOut + qsNext.length * stW0) ((capOut - qsNext.length) * stW0) from by rw [hstW_def])
    sep_apply (assn_bkBufOfActive_split pscrEval hcur_len_m)
    sep_step -- more := odoP
    subst more_1
    sep_apply (assn_bkBufOfActive_split pscrEval hnext_len).symm
    have hrep_succ : BKStateSetRep qsNext
        (bkTargetSetStep arity B X Y Z J S1 S2 hX hY hZ m (odoVal cur bs + 1)) := by
      have h1 := hrepNext hX hY hZ; rwa [hbs_def] at h1
    sep_step -- _r := 0
    · rw [hcur_len_L0, hmore1]; simp only [↓reduceIte]
      zify at hTodo_le; wr_linarith
    · rw [BKEnumSizeInv_def]
      refine ⟨by split_ifs <;> wr_omega, hstep_spec.1, fun h1 => ?_, fun h0 => ?_⟩
      · have htrue : (odoNextModel cur bs).1 = true := by
          cases h : (odoNextModel cur bs).1
          · rw [h] at h1; simp at h1
          · rfl
        rw [hstep_spec.2.2.1 htrue]; exact hrep_succ
      · have hfalse : (odoNextModel cur bs).1 = false := by
          cases h : (odoNextModel cur bs).1
          · rfl
          · rw [h] at h0; simp at h0
        have hprod_eq := (hstep_spec.2.2.2 hfalse).2
        rw [hprod_eq, ← hbs_def, bkTargetSetStep_full] at hrep_succ
        exact hrep_succ
  · rw [BKEnumSizeInv_def] at hinv
    rcases hinv with ⟨_, hinv_1, _, hinv_3⟩
    have hrepDone := hinv_3 rfl
    have hcur_len_m : cur.length = m * bkNodeWords tw W := by rw [hinv_1.1, hbs_len, ← hL0_def, ← hstr_def]
    have hbuf_len_stW : (bkBufOfActive tw W m cur).length = stW0 := by
      rw [← hstW_def]; exact bkBufOfActive_length tw W m hmM hcur_len_m
    have hbs_len_m : bs.length = m * str0 := by rw [hbs_len, ← hL0_def]
    sep_apply (Assn.list_le_block (a := pscrEval) hbuf_len_stW)
    sep_apply (Assn.list_le_block (a := pscrEval + stW0) hbs_len_m)
    sep_apply hsplit_scr.symm
    have hrep_out : ∀ (hX' : X ⊆ B) (hY' : Y ⊆ B) (hZ' : Z ⊆ B),
        BKStateSetRep qsOut (bkTargetSetLt arity B X Y Z J S1 S2 hX' hY' hZ' (m + 1)) :=
      fun _ _ _ => hrepDone
    sep_step -- return lenOut
  · rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero]
    simp only [↓reduceIte, Nat.sub_zero]
    have hmul : (bs.prod : ℤ) * (stepC : ℤ) ≤
        ((((M0 + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 : ℕ) : ℤ) * (stepC : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right stepC hprod_le
    rw [h_1]
    dsimp only [M0] at hmul hTob_le
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    zify at hTob_le; wr_linarith
  · rw [BKEnumSizeInv_def]
    have hrep_zero : odoVal (List.replicate L0 0) bs = 0 := by
      rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len]]
      exact odoVal_replicate_zero bs
    refine ⟨by wr_omega, ⟨by simp [hbs_len], fun k hk => by simp [hbs_pos _ (List.getElem_mem (by rw [hbs_len]; simpa using hk))]⟩,
      fun _ => ?_, fun h0 => by wr_omega⟩
    rw [hrep_zero, bkTargetSetStep_zero]; exact hrepIn'

end BKEnumSize

end MinorDecomp.Dyn
