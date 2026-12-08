module

public import MinorDecomp.Dyn.WramBKTransBase
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Same-Trunk Join Searches (`bkCheckZStep`, `bkCheckZ`, `bkCheckYZStep`, `bkCheckYZ`)

Implements and verifies the inner (`bkCheckZ`) and outer (`bkCheckYZ`) 1-`while`-loop existential
searches over typical-sequence assignments on `qB`'s trunk (`[Dyn2023, Lemma A.3]`), sharing a
single parameterized odometer search procedure `bkTrunkSearch` (`bkTrunkSearch_meets`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Parameterized Trunk Odometer Search (`bkTrunkSearch`) -/

section BKTrunkSearch

/-- Parameterized 1-`while`-loop existential search over `seq` on `qB`'s trunk:
copies `qB` into `pscr`, enumerates all mixed-radix odometer assignments in `pscr + stW`,
loads each into `pqCand`, and calls `stepP(pqB, pqCand, tw, W, b, a0..a5, ptail)`. -/
wram_def bkTrunkSearch (copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ)
    (pqB, tw, W, b, a0, a1, a2, a3, a4, a5, pscr) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  seqCap := M * (2 * tw + 4)
  pqCand := pscr
  pseq := pqCand + stW
  pseqB := pseq + seqCap
  ptail := pseqB + seqCap
  _r := copySliceP(pqB, 0, pqCand, 0, stW)
  m := mem[pqB]
  L := m * (2 * tw + 4)
  _r := fillP(pseq, L, 0)
  _r := seqBoundsP(pseqB, tw, m)
  more := 1
  while more {
    _r := loadSeqsP(pqCand, pseq, tw, W, m)
    ok := stepP(pqB, pqCand, tw, W, b, a0, a1, a2, a3, a4, a5, ptail)
    if ok == 1 { return 1 }
    more := odoP(pseq, pseqB, L)
    _r := 0
  }
  return 0
}

abbrev bkCheckZ := bkTrunkSearch
abbrev bkCheckYZ := bkTrunkSearch

/-- Shared scratch size `stW + 2 * M * (2 * tw + 4) + tailW` for `bkTrunkSearch`. -/
def bkTrunkScrWords (tailW : ℕ → ℕ → ℕ) (tw W : ℕ) : ℕ :=
  bkStateWords tw W + 2 * bkMaxNodes W * (2 * tw + 4) + tailW tw W

/-- Case record instantiating `bkTrunkSearch` for either `bkCheckZ` or `bkCheckYZ`. -/
structure BKTrunkSearchCase where
  Ctx : Type
  tw : Ctx → ℕ
  W : Ctx → ℕ
  qB : (c : Ctx) → BKState (tw c) (W c)
  B : Ctx → Finset ℕ
  tailW : ℕ → ℕ → ℕ
  tailW_pos : ∀ tw W, 0 < tailW tw W
  ctxAssn : Ctx → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Assn
  ctxValid : Ctx → Prop
  qB_valid : ∀ c, ctxValid c → (qB c).IsValid (B c).card
  stepHit : (c : Ctx) → List ℕ → Prop
  seqPred : (c : Ctx) → (seq : Fin (qB c).1.1 → BKTypicalSeq (tw c)) →
    BKState.IsValid (⟨(qB c).1, ⟨(qB c).2.parent, (qB c).2.alpha, seq⟩⟩ : BKState (tw c) (W c)) (B c).card → Prop
  existsPred : Ctx → Prop
  hit_imp_exists : ∀ c buf, ctxValid c → stepHit c buf → existsPred c
  seq_imp_hit : ∀ c (seq : Fin (qB c).1.1 → BKTypicalSeq (tw c)) hq,
    ctxValid c → seqPred c seq hq →
    stepHit c (encodeBKState (tw c) (W c) ⟨(qB c).1, ⟨(qB c).2.parent, (qB c).2.alpha, seq⟩⟩)
  exists_imp_seq : ∀ c, ctxValid c → existsPred c →
    ∃ (seq : Fin (qB c).1.1 → BKTypicalSeq (tw c)) (hq : _), seqPred c seq hq

noncomputable def bkTrunkStepSpec (cfg : BKTrunkSearchCase) (ws : ℕ) : Spec (cfg.Ctx × List ℕ) where
  pre := fun x args =>
    let c := x.1; let buf := x.2
    ⨆ (pqB : ℕ) (pqCand : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ) (a3 : ℕ) (a4 : ℕ) (a5 : ℕ) (ptail : ℕ),
      let tw := cfg.tw c; let W := cfg.W c
      ⌜args = [pqB, pqCand, tw, W, (cfg.B c).card, a0, a1, a2, a3, a4, a5, ptail] ∧
        cfg.ctxValid c ∧ BufZeroTail buf tw W ∧ buf.getD 0 0 ≤ bkMaxNodes W ∧
        bkStateWords tw W + cfg.tailW tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (encodeBKState tw W (cfg.qB c)) *
        Assn.list pqCand buf *
        cfg.ctxAssn c (a0, a1, a2, a3, a4, a5) *
        Assn.block ptail (cfg.tailW tw W)
  post := fun x args r =>
    let c := x.1; let buf := x.2
    ⨆ (pqB : ℕ) (pqCand : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ) (a3 : ℕ) (a4 : ℕ) (a5 : ℕ) (ptail : ℕ),
      let tw := cfg.tw c; let W := cfg.W c
      ⌜args = [pqB, pqCand, tw, W, (cfg.B c).card, a0, a1, a2, a3, a4, a5, ptail] ∧
        r = if cfg.stepHit c buf then 1 else 0⌝ *
        Assn.list pqB (encodeBKState tw W (cfg.qB c)) *
        Assn.list pqCand buf *
        cfg.ctxAssn c (a0, a1, a2, a3, a4, a5) *
        Assn.block ptail (cfg.tailW tw W)

noncomputable def bkTrunkSearchSpec (cfg : BKTrunkSearchCase) (ws : ℕ) : Spec cfg.Ctx where
  pre := fun c args =>
    ⨆ (pqB : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ) (a3 : ℕ) (a4 : ℕ) (a5 : ℕ) (pscr : ℕ),
      let tw := cfg.tw c; let W := cfg.W c
      ⌜args = [pqB, tw, W, (cfg.B c).card, a0, a1, a2, a3, a4, a5, pscr] ∧
        cfg.ctxValid c ∧
        bkStateWords tw W + bkTrunkScrWords cfg.tailW tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (encodeBKState tw W (cfg.qB c)) *
        cfg.ctxAssn c (a0, a1, a2, a3, a4, a5) *
        Assn.block pscr (bkTrunkScrWords cfg.tailW tw W)
  post := fun c args r =>
    ⨆ (pqB : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ) (a3 : ℕ) (a4 : ℕ) (a5 : ℕ) (pscr : ℕ),
      let tw := cfg.tw c; let W := cfg.W c
      ⌜args = [pqB, tw, W, (cfg.B c).card, a0, a1, a2, a3, a4, a5, pscr] ∧
        r = if cfg.existsPred c then 1 else 0⌝ *
        Assn.list pqB (encodeBKState tw W (cfg.qB c)) *
        cfg.ctxAssn c (a0, a1, a2, a3, a4, a5) *
        Assn.block pscr (bkTrunkScrWords cfg.tailW tw W)

private irreducible_def BKTrunkSearchInv (cfg : BKTrunkSearchCase) (c : cfg.Ctx) (bs : List ℕ)
    (more : ℕ) (cur buf : List ℕ) : Prop :=
  let tw := cfg.tw c; let W := cfg.W c; let qB := cfg.qB c
  more ≤ 1 ∧ OdoValid cur bs ∧ buf.length = bkStateWords tw W ∧
  BufZeroTail buf tw W ∧ buf.getD 0 0 = qB.1.1 ∧
  (∀ i < qB.1.1, ∀ r < W + 2,
    buf.getD (1 + i * bkNodeWords tw W + r) 0 =
      (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0) ∧
  (more = 1 → ∀ (seq : Fin qB.1.1 → BKTypicalSeq tw)
    (hq : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩ : BKState tw W) (cfg.B c).card),
      odoVal (bkFlatSeqs seq) bs < odoVal cur bs → ¬ cfg.seqPred c seq hq) ∧
  (more = 0 → ¬ cfg.existsPred c)

private lemma bkStepDims_bounds {tw W ws : ℕ}
    (hws : bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws) :
    let M0 := bkMaxNodes W; let stW0 := bkStateWords tw W
    2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 ∧
    1 + M0 * (W + 2 * tw + 6) = stW0 ∧
    M0 ≤ stW0 ∧ M0 < 2 ^ ws ∧ W + 1 < 2 ^ ws ∧ 2 * (W + 1) < 2 ^ ws ∧
    2 * (W + 1) * (W + 1) < 2 ^ ws ∧ 7 * (W + 1) < 2 ^ ws ∧
    W + 2 * tw + 6 < 2 ^ ws ∧ M0 * (W + 2 * tw + 6) < 2 ^ ws ∧
    stW0 < 2 ^ ws ∧ 1 < 2 ^ ws ∧ 1 ≤ bkWorkScrWords tw W ∧
    bkProjScratchWords tw W ≤ bkWorkScrWords tw W ∧
    bkCharScrWords tw W ≤ bkWorkScrWords tw W ∧
    bkStateWords tw W + bkProjScratchWords tw W + 64 < 2 ^ ws ∧
    bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws := by
  dsimp only
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = bkMaxNodes W := by unfold bkMaxNodes; ring
  have hstW_eq : 1 + bkMaxNodes W * (W + 2 * tw + 6) = bkStateWords tw W := by
    unfold bkStateWords bkNodeWords; ring
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  have hnw : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hpr : bkProjScratchWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hch : bkCharScrWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hwk : 1 ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords bkProjScratchWords; dsimp only; wr_omega
  refine ⟨hM_eq, hstW_eq, hM_le, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    hnw, by wr_omega, by wr_omega, by wr_omega, hwk, hpr, hch, by wr_omega, by wr_omega⟩

private lemma bkProjHasLe_iff {tw W : ℕ} {q : BKState tw W} {B Ssub : Finset ℕ}
    {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    (hsub : Ssub ⊆ B) (hq : q.IsValid B.card) (hrep : BKStateSetRep qs S) :
    (∃ q' ∈ qs, BufCharRel (encodeBKState tw W q')
        (encodeBKState tw W (projectCharModel tw W false q B Ssub hsub hq)) tw W 1) ↔
      (∃ q' ∈ S, BKCharLe q' (projectChar tw W false q B Ssub hsub hq)) := by
  have hiso := projectCharModel_iso tw W false q B Ssub hsub hq
  constructor
  · rintro ⟨q', hmem, hrel⟩
    have hle_m := (bufCharRel_encodeBKState_le_iff q' _).mp hrel
    exact (bkStateSetRep_le_iff hrep).mp ⟨q', hmem, (bkCharIso_bkCharLe_iff (bkCharIso_refl q') hiso).mp hle_m⟩
  · intro hleS
    obtain ⟨q', hmem, hle_c⟩ := (bkStateSetRep_le_iff hrep).mpr hleS
    have hle_m := (bkCharIso_bkCharLe_iff (bkCharIso_refl q') (bkCharIso_symm hiso)).mp hle_c
    exact ⟨q', hmem, (bufCharRel_encodeBKState_le_iff q' _).mpr hle_m⟩

set_option maxHeartbeats 800000 in
theorem bkTrunkSearch_meets (cfg : BKTrunkSearchCase) {ws : ℕ} {prog : Program}
    {f copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ}
    {Tcs Tfill Todo : ℕ → ℕ} {Tsb Tls : ℕ → ℕ → ℕ} {Tstep : cfg.Ctx → ℕ}
    (hp : prog.procs[f]? = some (bkTrunkSearch copySliceP fillP seqBoundsP loadSeqsP stepP odoP))
    (hcs : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcs x.2.2.2.2))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hsb : Meets ws prog seqBoundsP ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ => Tsb tw m))
    (hls : Meets ws prog loadSeqsP ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ => Tls tw m))
    (hstep : Meets ws prog stepP ((bkTrunkStepSpec cfg ws).withCost fun x _ => Tstep x.1))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b)
    (hsb_mono : ∀ tw m1 m2, m1 ≤ m2 → Tsb tw m1 ≤ Tsb tw m2)
    (hls_mono : ∀ tw m1 m2, m1 ≤ m2 → Tls tw m1 ≤ Tls tw m2)
    (hodo_mono : ∀ a b, a ≤ b → Todo a ≤ Todo b) :
    Meets ws prog f ((bkTrunkSearchSpec cfg ws).withCost fun c _ =>
      let tw := cfg.tw c; let W := cfg.W c
      let M := bkMaxNodes W
      let Lmax := M * (2 * tw + 4)
      let Pmax := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
      let step := Tls tw M + Tstep c + Todo Lmax + 120
      Tcs (bkStateWords tw W) + Tfill Lmax + Tsb tw M + Pmax * step + 160) := by
  sep_enter c with hcv hws
  set tw := cfg.tw c; set W := cfg.W c; set qB := cfg.qB c; set B := cfg.B c
  have hqB : qB.IsValid B.card := cfg.qB_valid c hcv
  sep_apply (show Assn.block pscr (bkTrunkScrWords cfg.tailW tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkTrunkScrWords cfg.tailW tw W⌝ * Assn.list pscr initS from rfl)
  sep_words
  have hscr_pos : 0 < bkTrunkScrWords cfg.tailW tw W := by unfold bkTrunkScrWords bkStateWords; wr_omega
  have hscr_end : pscr + bkTrunkScrWords cfg.tailW tw W ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [h]; exact hscr_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pscr) h)
  let M0 := bkMaxNodes W
  have hM0_def : bkMaxNodes W = M0 := rfl
  generalize hstW_def : bkStateWords tw W = stW0
  generalize hSC_def : M0 * (2 * tw + 4) = SC0
  wr_set m := qB.1.1
  have hmM : m ≤ M0 := by rw [← hM0_def]; exact Nat.lt_succ_iff.mp qB.1.2
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hscr_sum : bkTrunkScrWords cfg.tailW tw W = stW0 + SC0 + SC0 + cfg.tailW tw W := by
    unfold bkTrunkScrWords; rw [hstW_def, hM0_def]
    have : 2 * M0 * (2 * tw + 4) = 2 * SC0 := by rw [← hSC_def]; ring
    wr_omega
  have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
  have hM0_lt : M0 < 2 ^ ws := by wr_omega
  have hM_expr_lt : 2 * (cfg.W c + 1) * (cfg.W c + 1) + 7 * (cfg.W c + 1) < 2 ^ ws := by
    change 2 * (W + 1) * (W + 1) + 7 * (W + 1) < 2 ^ ws; rw [hM_eq]; exact hM0_lt
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_omega
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hstW_lt : stW0 < 2 ^ ws := by wr_omega
  have hstW_expr_lt : 1 + M0 * (cfg.W c + 2 * cfg.tw c + 6) < 2 ^ ws := by
    change 1 + M0 * (W + 2 * tw + 6) < 2 ^ ws; rw [hstW_eq]; exact hstW_lt
  have h2tw4_lt : 2 * tw + 4 < 2 ^ ws := by wr_omega
  have hSC_lt : SC0 < 2 ^ ws := by wr_omega
  have htail_pos : 0 < cfg.tailW tw W := cfg.tailW_pos tw W
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step; rw [hSC_def] at hseqCap; subst seqCap
  sep_step; sep_step; sep_step; sep_step
  have hL_le_SC : m * (2 * tw + 4) ≤ SC0 := by rw [← hSC_def]; exact Nat.mul_le_mul_right _ hmM
  have hsplit_scr : Assn.block pscr (bkTrunkScrWords cfg.tailW tw W) =
      Assn.block pscr stW0 *
      Assn.block (pscr + stW0) (m * (2 * tw + 4)) * Assn.block (pscr + stW0 + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)) *
      Assn.block pseqB (m * (2 * tw + 4)) * Assn.block (pseqB + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)) *
      Assn.block (pseqB + SC0) (cfg.tailW tw W) := by
    have htot : bkTrunkScrWords cfg.tailW tw W = stW0 + (SC0 + (SC0 + cfg.tailW tw W)) := by wr_omega
    rw [htot]; repeat rw [Assn.block_add]
    rw [← hpseqB, block_prefix_split (pscr + stW0) (m * (2 * tw + 4)) SC0 hL_le_SC,
      block_prefix_split pseqB (m * (2 * tw + 4)) SC0 hL_le_SC]; ac_rfl
  sep_apply hsplit_scr
  sep_apply (show Assn.block pscr stW0 =
    ⨆ initC : List ℕ, ⌜initC.length = stW0⌝ * Assn.list pscr initC from rfl)
  have hqB_len : (encodeBKState tw W qB).length = stW0 := by rw [← hstW_def]; exact encodeBKState_length tw W qB
  have hqB_len' : (encodeBKState (cfg.tw c) (cfg.W c) qB).length = stW0 := hqB_len
  sep_step -- copySliceP
  have hcopied : initC.take 0 ++ (((encodeBKState tw W qB).drop 0).take stW0 ++ initC.drop (0 + stW0)) =
      encodeBKState tw W qB := by
    simp [List.take_of_length_le (le_of_eq hqB_len), List.drop_eq_nil_of_le (le_of_eq h_1)]
  sep_apply (show Assn.list pscr (initC.take 0 ++ (((encodeBKState tw W qB).drop 0).take stW0 ++ initC.drop (0 + stW0))) =
      Assn.list pscr (encodeBKState tw W qB) from by rw [hcopied])
  have hqB_pos : 0 < (encodeBKState tw W qB).length := by rw [encodeBKState_length]; unfold bkStateWords; wr_omega
  have hqB_0 : (encodeBKState tw W qB)[0]'hqB_pos = m := encodeBKState_getElem_zero tw W qB
  sep_step; rw [hqB_0] at hm_1; subst m_1
  generalize hL0_def : m * (2 * tw + 4) = L0
  have hL0_le_SC : L0 ≤ SC0 := by rw [← hL0_def]; exact hL_le_SC
  have hL0_lt : L0 < 2 ^ ws := by wr_omega
  sep_step; rw [hL0_def] at hL; subst L
  sep_apply (show Assn.block (pscr + stW0) (m * (2 * tw + 4)) =
    ⨆ initSeq : List ℕ, ⌜initSeq.length = L0⌝ * Assn.list (pscr + stW0) initSeq from by rw [hL0_def]; rfl)
  sep_step -- fillP
  sep_apply (show Assn.list (pscr + stW0) (List.replicate initSeq.length 0) =
    Assn.list (pscr + stW0) (List.replicate L0 0) from by rw [h_2])
  have h2tw_le_stW : 2 * tw + 4 ≤ stW0 := by
    have h1 : 0 < bkMaxNodes W := by unfold bkMaxNodes; positivity
    have h2 := Nat.le_mul_of_pos_left (W + 2 * tw + 6) h1
    rw [← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hsb_ws : m * (2 * tw + 4) + 2 * tw + 16 < 2 ^ ws := by rw [hL0_def]; wr_omega
  sep_step from (tw, m); sep_step -- seqBoundsP; more := 1
  generalize hbs_def : bkSeqOdoBounds tw m = bs
  have hbs_len : bs.length = L0 := by rw [← hbs_def, ← hL0_def]; exact bkSeqOdoBounds_length tw m
  have hbs_pos : ∀ x ∈ bs, 0 < x := by rw [← hbs_def]; exact bkSeqOdoBounds_pos tw m
  have hprod_pos : 0 < bs.prod := odoProd_pos hbs_pos
  have hprod_le : bs.prod ≤ ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 := by
    rw [← hbs_def, bkSeqOdoBounds_prod]; exact Nat.pow_le_pow_right (by positivity) hmM
  generalize hstepC_def : Tls tw M0 + Tstep c + Todo SC0 + 120 = stepC
  have hTls_le : Tls tw m ≤ Tls tw M0 := hls_mono tw m M0 hmM
  have hTsb_le : Tsb tw m ≤ Tsb tw M0 := hsb_mono tw m M0 hmM
  have hTfill_le : Tfill L0 ≤ Tfill SC0 := hfill_mono L0 SC0 hL0_le_SC
  have hTodo_le : Todo L0 ≤ Todo SC0 := hodo_mono L0 SC0 hL0_le_SC
  have hws_tail : bkStateWords tw W + cfg.tailW tw W + 64 < 2 ^ ws := by
    unfold bkTrunkScrWords at hws; wr_omega
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pqB, tw, W, B.card, a0, a1, a2, a3, a4, a5, pscr,
        M0, stW0, SC0, pscr, pscr + stW0, pseqB, pseqB + SC0,
        st.2.2.2.1, m, L0, st.1, st.2.2.2.2],
      BKTrunkSearchInv cfg c bs st.1 st.2.1 st.2.2.1,
      (if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0) * stepC + 12,
      [Assn.list pqB (encodeBKState tw W qB),
       cfg.ctxAssn c (a0, a1, a2, a3, a4, a5),
       Assn.list pscr st.2.2.1,
       Assn.list (pscr + stW0) st.2.1,
       Assn.block (pscr + stW0 + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)),
       Assn.list pseqB bs,
       Assn.block (pseqB + m * (2 * tw + 4)) (SC0 - m * (2 * tw + 4)),
       Assn.block (pseqB + SC0) (cfg.tailW tw W)]⟩ : SInv))
    (fun st => if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0)
    from (1, List.replicate L0 0, encodeBKState tw W qB, 0, 0)
    with ⟨more, cur, buf, r0, ok0⟩
  · rw [BKTrunkSearchInv_def] at hinv
    rcases hinv with ⟨hinv_0, hinv_1, hinv_2, hinv_3, hinv_4, hinv_5, hinv_6, hinv_7⟩
    have hmore1 : more = 1 := by wr_omega
    have hcur_len : cur.length = m * (2 * tw + 4) := by rw [hinv_1.1, hbs_len, ← hL0_def]
    have hval_lt : odoVal cur bs < bs.prod := odoVal_lt_prod hinv_1
    have hmeas_pos : 0 < bs.prod - odoVal cur bs := by wr_omega
    have hzt_next := bkLoadSeqsLoop_zeroTail hinv_3 hinv_4 (Nat.lt_succ_iff.mp qB.1.2) hcur_len
    wr_set buf' := bkLoadSeqsLoop buf cur tw W m
    have hzt_next1 : BufZeroTail buf' tw W := hzt_next.1
    have hbuf'_len : buf'.length = bkStateWords tw W := hzt_next.1.1
    have hbuf'_m_le : buf'.getD 0 0 ≤ bkMaxNodes W := by rw [hzt_next.2]; exact Nat.lt_succ_iff.mp qB.1.2
    have hbuf'_pres : ∀ i < m, ∀ r < W + 2,
        buf'.getD (1 + i * bkNodeWords tw W + r) 0 =
          (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0 := fun i hi r hr => by
      rw [bkLoadSeqsLoop_pres_prefix hinv_2 (Nat.lt_succ_iff.mp qB.1.2) hcur_len i hi r hr]
      exact hinv_5 i hi r hr
    have hcur_miss_step : (¬ cfg.stepHit c buf') →
        ∀ (seq : Fin m → BKTypicalSeq tw)
          (hq : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩ : BKState tw W) B.card),
          odoVal (bkFlatSeqs seq) bs < odoVal cur bs + 1 → ¬ cfg.seqPred c seq hq := by
      intro hmiss_cur seq hq hlt_succ hsp
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt_succ) with hlt' | heq_v
      · exact hinv_6 hmore1 seq hq hlt' hsp
      · have hodo_f : OdoValid (bkFlatSeqs seq) bs := by
          rw [← hbs_def]; exact (bkFlatSeqs_odoValid_and_load qB seq hq).1
        have hcur_f : cur = bkFlatSeqs seq := (odoVal_injective hodo_f hinv_1 heq_v).symm
        have hbuf_eq : buf' = encodeBKState tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩ :=
          bkLoadSeqsLoop_eq_encode_of_flat hinv_3 hinv_4 hinv_5 hcur_len seq hcur_f hq
        exact hmiss_cur (by rw [hbuf_eq]; exact cfg.seq_imp_hit c seq hq hcv hsp)
    have hstep_spec := odoNextModel_spec hinv_1
    have hcur_len' : cur.length = L0 := by rw [hcur_len, hL0_def]
    have hmeas_dec : (if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0) <
        (if more = 1 then bs.prod - odoVal cur bs else 0) := by
      cases hm_b : (odoNextModel cur bs).1 with
      | true => have hv_eq := hstep_spec.2.2.1 hm_b; simp only [↓reduceIte, hmore1, hv_eq]; wr_omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, hmore1]; wr_omega
    have hcred_dec' : ((if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0 : ℕ) : ℤ) * (stepC : ℤ) ≤
        ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by
      exact_mod_cast (show (if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0) * stepC ≤
          (bs.prod - odoVal cur bs - 1) * stepC by
        cases hm_b : (odoNextModel cur bs).1 with
        | true =>
          have hv_eq := hstep_spec.2.2.1 hm_b; simp only [↓reduceIte, hv_eq]
          rw [show bs.prod - (odoVal cur bs + 1) = bs.prod - odoVal cur bs - 1 by wr_omega]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, Nat.zero_mul]; exact Nat.zero_le _)
    have hsc : (stepC : ℤ) = Tls tw M0 + Tstep c + Todo SC0 + 120 := by rw [← hstepC_def]; push_cast; ring
    have hstep_mul : ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) =
        (stepC : ℤ) + ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by
      have : bs.prod - odoVal cur bs = 1 + (bs.prod - odoVal cur bs - 1) := by wr_omega
      conv_lhs => rw [this]
      push_cast; ring
    sep_step -- loadSeqsP
    sep_step from (c, buf') with hok -- stepP
    sep_step -- if ok == 1
    · have hhit : cfg.stepHit c buf' := by by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
      have hex : cfg.existsPred c := cfg.hit_imp_exists c buf' hcv hhit
      have hbuf_len_stW : buf'.length = stW0 := by rw [hbuf'_len, hstW_def]
      have hbs_len_m : bs.length = m * (2 * tw + 4) := by rw [hbs_len, ← hL0_def]
      sep_apply (Assn.list_le_block (a := pscr) hbuf_len_stW)
      sep_apply (Assn.list_le_block (a := pscr + stW0) hcur_len)
      sep_apply (Assn.list_le_block (a := pseqB) hbs_len_m)
      sep_apply hsplit_scr.symm
      have hret1 : (1 : ℕ) = if cfg.existsPred c then 1 else 0 := (ite_eq_left hex).symm
      sep_step -- return 1
      have hmul : (stepC : ℤ) ≤ ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left stepC hmeas_pos
      rw [hmore1]; simp only [↓reduceIte]; zify at hTls_le hTodo_le; wr_linarith
    · have hmiss_cur : ¬ cfg.stepHit c buf' := by intro hh; rw [ite_eq_left hh] at hok; wr_omega
      sep_step; sep_step; subst more_1; sep_step
      · rw [hmore1, hcur_len']; simp only [↓reduceIte]; zify at hTls_le hTodo_le; wr_linarith
      · rw [BKTrunkSearchInv_def]
        refine ⟨by split_ifs <;> wr_omega, hstep_spec.1, hbuf'_len, hzt_next.1, hzt_next.2,
          hbuf'_pres, fun h1 => ?_, fun h0 => ?_⟩
        · have htrue : (odoNextModel cur bs).1 = true := by
            cases h : (odoNextModel cur bs).1 with
            | false => rw [h] at h1; simp at h1
            | true => rfl
          rw [hstep_spec.2.2.1 htrue]; exact hcur_miss_step hmiss_cur
        · have hfalse : (odoNextModel cur bs).1 = false := by
            cases h : (odoNextModel cur bs).1 with
            | false => rfl
            | true => rw [h] at h0; simp at h0
          have hprod_eq := (hstep_spec.2.2.2 hfalse).2
          intro hex; obtain ⟨seq, hq, hsp⟩ := cfg.exists_imp_seq c hcv hex
          have hodo_f : OdoValid (bkFlatSeqs seq) bs := by
            rw [← hbs_def]; exact (bkFlatSeqs_odoValid_and_load qB seq hq).1
          exact hcur_miss_step hmiss_cur seq hq (by rw [hprod_eq]; exact odoVal_lt_prod hodo_f) hsp
  · rw [BKTrunkSearchInv_def] at hinv
    rcases hinv with ⟨_, hinv_1, hinv_2, _, _, _, _, hinv_7⟩
    have hnot_ex : ¬ cfg.existsPred c := hinv_7 rfl
    have hbuf_len_stW : buf.length = stW0 := by rw [hinv_2, hstW_def]
    have hcur_len_m : cur.length = m * (2 * tw + 4) := by rw [hinv_1.1, hbs_len, ← hL0_def]
    have hbs_len_m : bs.length = m * (2 * tw + 4) := by rw [hbs_len, ← hL0_def]
    sep_apply (Assn.list_le_block (a := pscr) hbuf_len_stW)
    sep_apply (Assn.list_le_block (a := pscr + stW0) hcur_len_m)
    sep_apply (Assn.list_le_block (a := pseqB) hbs_len_m)
    sep_apply hsplit_scr.symm
    have hret0 : (0 : ℕ) = if cfg.existsPred c then 1 else 0 := (ite_eq_right hnot_ex).symm
    sep_step -- return 0
  · rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero]
    simp only [↓reduceIte, Nat.sub_zero]
    have hmul : (bs.prod : ℤ) * (stepC : ℤ) ≤
        ((((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M0 : ℕ) : ℤ) * (stepC : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right stepC hprod_le
    rw [h_2]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    zify at hTfill_le hTsb_le; wr_linarith
  · rw [BKTrunkSearchInv_def]
    refine ⟨by wr_omega, ⟨by simp [hbs_len], fun k hk => by simp [hbs_pos _ (List.getElem_mem (by rw [hbs_len]; simpa using hk))]⟩,
      encodeBKState_length tw W qB, encodeBKState_zeroTail tw W qB, encodeBKState_getD_zero tw W qB,
      fun _ _ _ _ => rfl,
      fun _ _ _ hlt => by rw [show List.replicate L0 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero] at hlt; wr_omega,
      fun h0 => by wr_omega⟩

end BKTrunkSearch

/-! ## Section 2: Inner Search (`bkCheckZStep` & `bkCheckZ`) -/

section BKCheckZ

wram_def bkCheckZStep (validWrapP joinWrapP projP hasLeP : ℕ)
    (pqB, pqZ, tw, W, b, pqY, psubZ, pS2, len2, u0, u1, ptail) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  pqProj := ptail
  pwork := pqProj + stW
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

def BufCheckZHit {tw W : ℕ} (qB qY : BKState tw W) (B Z : Finset ℕ) (S2 : Finset (BKState tw W))
    (hZ : Z ⊆ B) (bufZ : List ℕ) : Prop :=
  ∃ (qZ : BKState tw W) (hqZ : qZ.IsValid B.card),
    bufZ = encodeBKState tw W qZ ∧
    BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W ∧
    ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false qZ B Z hZ hqZ)

noncomputable def bkCheckZCase : BKTrunkSearchCase where
  Ctx := Σ tw W : ℕ, BKState tw W × BKState tw W × Finset ℕ × Finset ℕ ×
    List (BKState tw W) × Finset (BKState tw W)
  tw := fun c => c.1
  W := fun c => c.2.1
  qB := fun c => c.2.2.1
  B := fun c => c.2.2.2.2.1
  tailW := fun tw W => bkStateWords tw W + bkWorkScrWords tw W
  tailW_pos := fun tw W => by unfold bkStateWords; wr_omega
  ctxAssn := fun ⟨tw, W, _, qY, B, Z, qs2, _⟩ a =>
    ⌜a.2.2.2.1 = qs2.length ∧ a.2.2.2.2.1 = 0 ∧ a.2.2.2.2.2 = 0⌝ *
      Assn.list a.1 (encodeBKState tw W qY) *
      Assn.list a.2.1 (subIndicator W B Z) *
      Assn.list a.2.2.1 (encodeBKStateList tw W qs2)
  ctxValid := fun ⟨_, _, qB, qY, B, Z, qs2, S2⟩ =>
    Z ⊆ B ∧ qB.IsValid B.card ∧ qY.IsValid B.card ∧ BKStateSetRep qs2 S2
  qB_valid := fun _ h => h.2.1
  stepHit := fun ⟨_, _, qB, qY, B, Z, _, S2⟩ buf =>
    ∃ hZ : Z ⊆ B, BufCheckZHit qB qY B Z S2 hZ buf
  seqPred := fun ⟨tw, W, qB, qY, B, Z, _, S2⟩ seq hqz =>
    ∃ hZ : Z ⊆ B,
      BufJoinSame (encodeBKState tw W qY)
        (encodeBKState tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩ : BKState tw W))
        (encodeBKState tw W qB) tw W ∧
      ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩ B Z hZ hqz)
  existsPred := fun ⟨_, _, qB, qY, B, Z, _, S2⟩ =>
    ∃ hZ : Z ⊆ B, BKHasJoinZ B Z S2 hZ qB qY
  hit_imp_exists := fun ⟨_, _, _, _, _, _, _, _⟩ _ hcv ⟨hZ, qZ, hqZ, _, hjs, hle⟩ =>
    let ⟨seqZ, hseq⟩ := exists_seqZ_of_bufJoinSame hcv.2.1 hqZ hjs
    ⟨hZ, seqZ, hseq ▸ hqZ, hseq ▸ hjs, hseq ▸ hle⟩
  seq_imp_hit := fun ⟨_, _, qB, _, _, _, _, _⟩ seq hq _ ⟨hZ, hjs, hle⟩ =>
    ⟨hZ, ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩, hq, rfl, hjs, hle⟩
  exists_imp_seq := fun _ _ ⟨hZ, seqZ, hqz, hjs, hle⟩ => ⟨seqZ, hqz, hZ, hjs, hle⟩

noncomputable def bkCheckZStepSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × BKState tw W × List ℕ × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qB, qY, bufZ, B, Z, qs2, S2⟩ args =>
    (bkTrunkStepSpec bkCheckZCase ws).pre (⟨tw, W, qB, qY, B, Z, qs2, S2⟩, bufZ) args
  post := fun ⟨tw, W, qB, qY, bufZ, B, Z, qs2, S2⟩ args r =>
    (bkTrunkStepSpec bkCheckZCase ws).post (⟨tw, W, qB, qY, B, Z, qs2, S2⟩, bufZ) args r

noncomputable def bkCheckZSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × BKState tw W × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W)) :=
  bkTrunkSearchSpec bkCheckZCase ws

private lemma bkCheckZScrWords_eq_trunk (tw W : ℕ) :
    bkCheckZScrWords tw W = bkTrunkScrWords bkCheckZCase.tailW tw W := by
  unfold bkCheckZScrWords bkTrunkScrWords bkCheckZCase; dsimp only; wr_omega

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
      Tv tw W B.card + Tj tw W + Tpr tw W + Tle tw W qs2.length + 100) := by
  sep_enter ⟨tw, W, qB, qY, bufZ, B, Z, qs2, S2⟩ with hcv hzt hm_le hws
  rcases hcv with ⟨hZ, hqB, hqY, hrep2⟩
  dsimp only [bkCheckZCase] at *
  sep_apply (show Assn.block ptail (bkStateWords tw W + bkWorkScrWords tw W) =
    ⨆ initT : List ℕ, ⌜initT.length = bkStateWords tw W + bkWorkScrWords tw W⌝ * Assn.list ptail initT from rfl)
  sep_words
  have hctxZ_eq : Assn.list a0 (encodeBKState tw W qY) * Assn.list a1 (subIndicator W B Z) *
      Assn.list a2 (encodeBKStateList tw W qs2) =
      bkCheckZCase.ctxAssn ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ (a0, a1, a2, a3, a4, a5) := by
    simp [bkCheckZCase, h, h_1, h_2]
  have htailZ_eq : Assn.block ptail (bkStateWords tw W + bkWorkScrWords tw W) =
      Assn.block ptail (bkCheckZCase.tailW (bkCheckZCase.tw ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)
        (bkCheckZCase.W ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)) := rfl
  have htail_pos : 0 < bkStateWords tw W + bkWorkScrWords tw W := by unfold bkStateWords; wr_omega
  have htail_end : ptail + (bkStateWords tw W + bkWorkScrWords tw W) ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := ptail) (by assumption : initT.length = bkStateWords tw W + bkWorkScrWords tw W))
  have hwk_v : bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws := by wr_omega
  obtain ⟨hM_eq, hstW_eq, _, hM0_lt, hW1_lt, h2W1_lt, h2W1sq_lt, h7W1_lt, hnw_lt, hM0nw_lt,
    hstW_lt, h1_ws, hwk_pos, hpr_le_wk, hch_le_wk, hws_pr, hws_le⟩ := bkStepDims_bounds hwk_v
  generalize hM_def : bkMaxNodes W = M0 at hM_eq hstW_eq hM0_lt hM0nw_lt
  generalize hstW_def : bkStateWords tw W = stW0 at hstW_eq hstW_lt
  have hsplit_t : Assn.block ptail (bkStateWords tw W + bkWorkScrWords tw W) =
      Assn.block ptail stW0 * Assn.block (ptail + stW0) (bkWorkScrWords tw W) := by
    rw [hstW_def, Assn.block_add]
  have hB_join := encodeBKState_join_preconds hqB; have hY_join := encodeBKState_join_preconds hqY
  have hB_len : (encodeBKState tw W qB).length = bkStateWords tw W := encodeBKState_length tw W qB
  have hY_len : (encodeBKState tw W qY).length = bkStateWords tw W := encodeBKState_length tw W qY
  have hBm_le : (encodeBKState tw W qB).getD 0 0 ≤ bkMaxNodes W := by rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qB.1.2
  have hYm_le : (encodeBKState tw W qY).getD 0 0 ≤ bkMaxNodes W := by rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qY.1.2
  have hB_j1 := hB_join.1; have hY_j1 := hY_join.1; have hB_j2 := hB_join.2; have hY_j2 := hY_join.2
  have hB_j2a : ∀ i < (encodeBKState tw W qB).getD 0 0, (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := fun i hi => (hB_join.2 i hi).1
  have hB_j2b : ∀ i < (encodeBKState tw W qB).getD 0 0, ∀ j < (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 2) 0, (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1 := fun i hi => (hB_join.2 i hi).2
  have hY_j2a : ∀ i < (encodeBKState tw W qY).getD 0 0, (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := fun i hi => (hY_join.2 i hi).1
  have hY_j2b : ∀ i < (encodeBKState tw W qY).getD 0 0, ∀ j < (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 2) 0, (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1 := fun i hi => (hY_join.2 i hi).2
  have hbuf_len : bufZ.length = bkStateWords tw W := hzt.1
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step; sep_step
  sep_apply hsplit_t
  sep_step -- ok := validWrapP
  sep_step -- if ok == 1
  · have hval_ok : BufValid bufZ tw W B.card := by by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
    obtain ⟨qZ, hqZ_eq, hqZ_val⟩ := (bufValid_iff_exists_encodeBKState hzt).mp hval_ok
    have hZ_len : (encodeBKState tw W qZ).length = bkStateWords tw W := encodeBKState_length tw W qZ
    have hZm_le : (encodeBKState tw W qZ).getD 0 0 ≤ bkMaxNodes W := by rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qZ.1.2
    have hZ_join := encodeBKState_join_preconds hqZ_val; have hZ_j1 := hZ_join.1; have hZ_j2 := hZ_join.2
    have hZ_j2a : ∀ i < (encodeBKState tw W qZ).getD 0 0, (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := fun i hi => (hZ_join.2 i hi).1
    have hZ_j2b : ∀ i < (encodeBKState tw W qZ).getD 0 0, ∀ j < (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 2) 0, (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1 := fun i hi => (hZ_join.2 i hi).2
    sep_apply (congrArg (Assn.list pqCand) hqZ_eq)
    sep_step; sep_step; sep_step -- seq_assoc; joinWrapP; if ok == 1
    · have hjs_ok : BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W := by
        by_contra hno; rw [ite_eq_right hno] at hok_1; wr_omega
      sep_apply (block_prefix_split (ptail + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk)
      sep_apply (show Assn.block ptail stW0 = Assn.block ptail (bkStateWords tw W) from by rw [hstW_def])
      sep_step; sep_step from ⟨tw, W, qZ, B, Z, 0⟩ -- projP
      sep_apply (block_prefix_split (ptail + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk).symm
      generalize hqP_def : projectCharModel tw W (decide (0 ≠ 0)) qZ B Z hZ hqZ_val = qP
      have hqP_eq : qP = projectCharModel tw W false qZ B Z hZ hqZ_val := by rw [← hqP_def]; rfl
      sep_apply (block_prefix_split (ptail + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk)
      sep_step; sep_step from ⟨tw, W, qs2, qP⟩ -- hasLeP
      sep_apply (block_prefix_split (ptail + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk).symm
      have hproj_len : (encodeBKState tw W qP).length = stW0 := by rw [← hstW_def]; exact encodeBKState_length tw W qP
      sep_apply (Assn.list_le_block (a := ptail) hproj_len)
      sep_apply hsplit_t.symm
      sep_apply (congrArg (Assn.list pqCand) hqZ_eq.symm)
      sep_apply hctxZ_eq
      sep_apply htailZ_eq
      sep_step -- if ok == 1
      · have hle_S2 : ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false qZ B Z hZ hqZ_val) :=
          (bkProjHasLe_iff hZ hqZ_val hrep2).mp (by
            rw [← hqP_eq]; by_contra hno; rw [ite_eq_right hno] at hok_2; wr_omega)
        have hret1 : (1 : ℕ) = if bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ then 1 else 0 :=
          (ite_eq_left ⟨hZ, qZ, hqZ_val, hqZ_eq, hjs_ok, hle_S2⟩).symm
        sep_step
      · have hnot_le : ¬ ∃ q₂ ∈ S2, BKCharLe q₂ (projectChar tw W false qZ B Z hZ hqZ_val) := fun h => by
          have hrel := (bkProjHasLe_iff hZ hqZ_val hrep2).mpr h
          rw [← hqP_eq] at hrel; rw [ite_eq_left hrel] at hok_2; wr_omega
        have hmiss : ¬ bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ := by
          rintro ⟨_, qZ', _, heq', _, hle'⟩
          obtain rfl : qZ = qZ' := encodeBKState_injective tw W (hqZ_eq.symm.trans heq')
          exact hnot_le hle'
        have hret0 : (0 : ℕ) = if bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ then 1 else 0 :=
          (ite_eq_right hmiss).symm
        sep_step; sep_step
    · have hnot_js : ¬ BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W :=
        fun hjs => by rw [ite_eq_left hjs] at hok_1; wr_omega
      have hmiss : ¬ bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ := by
        rintro ⟨_, qZ', _, heq', hjs', _⟩
        obtain rfl : qZ = qZ' := encodeBKState_injective tw W (hqZ_eq.symm.trans heq')
        exact hnot_js hjs'
      have hret0 : (0 : ℕ) = if bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ then 1 else 0 :=
        (ite_eq_right hmiss).symm
      sep_apply hsplit_t.symm
      sep_apply (congrArg (Assn.list pqCand) hqZ_eq.symm)
      sep_apply hctxZ_eq
      sep_apply htailZ_eq
      sep_step; sep_step
  · have hnot_val : ¬ BufValid bufZ tw W B.card := fun hv' => by rw [ite_eq_left hv'] at hok; wr_omega
    have hmiss : ¬ bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ := by
      rintro ⟨_, qZ', hqZ', heq', _, _⟩
      exact hnot_val ((bufValid_iff_exists_encodeBKState hzt).mpr ⟨qZ', heq', hqZ'⟩)
    have hret0 : (0 : ℕ) = if bkCheckZCase.stepHit ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ bufZ then 1 else 0 :=
      (ite_eq_right hmiss).symm
    sep_apply hsplit_t.symm
    sep_apply hctxZ_eq
    sep_apply htailZ_eq
    sep_step; sep_step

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
  let Ts : bkCheckZCase.Ctx → ℕ := fun ⟨tw, W, _, _, B, _, qs2, _⟩ => Tstep tw W B.card qs2.length
  have hstep' : Meets ws prog stepP ((bkTrunkStepSpec bkCheckZCase ws).withCost fun x _ => Ts x.1) := by
    obtain ⟨body, hbp, ht⟩ := hstep
    exact ⟨body, hbp, fun ⟨⟨tw, W, qB, qY, B, Z, qs2, S2⟩, buf⟩ args =>
      ht ⟨tw, W, qB, qY, buf, B, Z, qs2, S2⟩ args⟩
  exact (bkTrunkSearch_meets bkCheckZCase (Tstep := Ts) hp hcs hfill hsb hls hstep' hodo
    hfill_mono hsb_mono hls_mono hodo_mono).withCost_mono (fun ⟨_, _, _, _, _, _, _, _⟩ _ => le_rfl)

end BKCheckZ

/-! ## Section 3: Outer Search (`bkCheckYZStep` & `bkCheckYZ`) -/

section BKCheckYZ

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
      ok := checkZP(pqB, tw, W, b, pqY, psubZ, pS2, len2, 0, 0, pscrZ)
      if ok == 1 { return 1 }
    }
  }
  return 0
}

def BufCheckYZHit {tw W : ℕ} (qB : BKState tw W) (B Y Z : Finset ℕ)
    (S1 S2 : Finset (BKState tw W)) (hY : Y ⊆ B) (hZ : Z ⊆ B) (bufY : List ℕ) : Prop :=
  ∃ (qY : BKState tw W) (hqY : qY.IsValid B.card),
    bufY = encodeBKState tw W qY ∧
    (∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qY B Y hY hqY)) ∧
    BKHasJoinZ B Z S2 hZ qB qY

lemma exists_seqY_of_hasJoinZ {tw W : ℕ} {B Z : Finset ℕ} {S2 : Finset (BKState tw W)}
    {hZ : Z ⊆ B} {qB qY : BKState tw W} (hqB : qB.IsValid B.card)
    (hhasZ : BKHasJoinZ B Z S2 hZ qB qY) :
    ∃ (seqY : Fin qB.1.1 → BKTypicalSeq tw),
      qY = ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩ := by
  rcases hhasZ with ⟨seqZ, _, hjs, _⟩
  let qzB : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
  have hcard := bkState_alpha_card_le_of_isValid hqB
  rcases (bufJoinSame_encodeBKState_iff qY qzB qB hcard).mp hjs with ⟨hY_eq, _, hpY, haY, _, _, _⟩
  rcases qY with ⟨mY, ⟨pY, aY, sY⟩⟩
  obtain rfl : mY = qB.1 := hY_eq
  refine ⟨sY, ?_⟩
  have hp : pY = qB.2.parent := funext fun i => by simpa using hpY i
  have ha : aY = qB.2.alpha := funext fun i => by simpa using haY i
  subst hp; subst ha; rfl

noncomputable def bkCheckYZCase : BKTrunkSearchCase where
  Ctx := Σ tw W : ℕ, BKState tw W × Finset ℕ × Finset ℕ × Finset ℕ ×
    List (BKState tw W) × Finset (BKState tw W) ×
    List (BKState tw W) × Finset (BKState tw W)
  tw := fun c => c.1
  W := fun c => c.2.1
  qB := fun c => c.2.2.1
  B := fun c => c.2.2.2.1
  tailW := bkCheckZScrWords
  tailW_pos := fun tw W => by unfold bkCheckZScrWords bkStateWords; wr_omega
  ctxAssn := fun ⟨tw, W, _, B, Y, Z, qs1, _, qs2, _⟩ a =>
    ⌜a.2.2.2.1 = qs1.length ∧ a.2.2.2.2.2 = qs2.length⌝ *
      Assn.list a.1 (subIndicator W B Y) *
      Assn.list a.2.1 (subIndicator W B Z) *
      Assn.list a.2.2.1 (encodeBKStateList tw W qs1) *
      Assn.list a.2.2.2.2.1 (encodeBKStateList tw W qs2)
  ctxValid := fun ⟨_, _, qB, B, Y, Z, qs1, S1, qs2, S2⟩ =>
    Y ⊆ B ∧ Z ⊆ B ∧ qB.IsValid B.card ∧ BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2
  qB_valid := fun _ h => h.2.2.1
  stepHit := fun ⟨_, _, qB, B, Y, Z, _, S1, _, S2⟩ buf =>
    ∃ (hY : Y ⊆ B) (hZ : Z ⊆ B), BufCheckYZHit qB B Y Z S1 S2 hY hZ buf
  seqPred := fun ⟨tw, W, qB, B, Y, Z, _, S1, _, S2⟩ seq hqy =>
    ∃ (hY : Y ⊆ B) (hZ : Z ⊆ B),
      (∃ q₁ ∈ S1, BKCharLe q₁
        (projectChar tw W false (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩ : BKState tw W) B Y hY hqy)) ∧
      BKHasJoinZ B Z S2 hZ qB ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩
  existsPred := fun ⟨_, _, qB, B, Y, Z, _, S1, _, S2⟩ =>
    ∃ (hY : Y ⊆ B) (hZ : Z ⊆ B), BKHasJoinYZ B Y Z S1 S2 hY hZ qB
  hit_imp_exists := fun ⟨_, _, _, _, _, _, _, _, _, _⟩ _ hcv ⟨hY, hZ, qY, hqY, _, hle, hhasZ⟩ =>
    let ⟨seqY, hseq⟩ := exists_seqY_of_hasJoinZ hcv.2.2.1 hhasZ
    ⟨hY, hZ, seqY, hseq ▸ hqY, hseq ▸ hle, hseq ▸ hhasZ⟩
  seq_imp_hit := fun ⟨_, _, qB, _, _, _, _, _, _, _⟩ seq hq _ ⟨hY, hZ, hle, hhasZ⟩ =>
    ⟨hY, hZ, ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seq⟩⟩, hq, rfl, hle, hhasZ⟩
  exists_imp_seq := fun _ _ ⟨hY, hZ, seqY, hqy, hle, hhasZ⟩ => ⟨seqY, hqy, hY, hZ, hle, hhasZ⟩

noncomputable def bkCheckYZStepSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, BKState tw W × List ℕ × Finset ℕ × Finset ℕ × Finset ℕ ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qB, bufY, B, Y, Z, qs1, S1, qs2, S2⟩ args =>
    (bkTrunkStepSpec bkCheckYZCase ws).pre (⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩, bufY) args
  post := fun ⟨tw, W, qB, bufY, B, Y, Z, qs1, S1, qs2, S2⟩ args r =>
    (bkTrunkStepSpec bkCheckYZCase ws).post (⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩, bufY) args r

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
  sep_enter ⟨tw, W, qB, bufY, B, Y, Z, qs1, S1, qs2, S2⟩ with hcv hzt hm_le hws
  rcases hcv with ⟨hY, hZ, hqB, hrep1, hrep2⟩
  dsimp only [bkCheckYZCase] at *
  sep_apply (show Assn.block ptail (bkCheckZScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkCheckZScrWords tw W⌝ * Assn.list ptail initS from rfl)
  sep_words
  have hctxYZ_eq : Assn.list a0 (subIndicator W B Y) * Assn.list a1 (subIndicator W B Z) *
      Assn.list a2 (encodeBKStateList tw W qs1) * Assn.list a4 (encodeBKStateList tw W qs2) =
      bkCheckYZCase.ctxAssn ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ (a0, a1, a2, a3, a4, a5) := by
    simp [bkCheckYZCase, h, h_1]
  have htailYZ_eq : Assn.block ptail (bkCheckZScrWords tw W) =
      Assn.block ptail (bkCheckYZCase.tailW (bkCheckYZCase.tw ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩)
        (bkCheckYZCase.W ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩)) := rfl
  have hscr_pos : 0 < bkCheckZScrWords tw W := by unfold bkCheckZScrWords bkStateWords; wr_omega
  have hscr_end : ptail + bkCheckZScrWords tw W ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := ptail) (by assumption : initS.length = bkCheckZScrWords tw W))
  have hwk_v : bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws := by
    unfold bkCheckZScrWords at hws; wr_omega
  obtain ⟨hM_eq, hstW_eq, _, hM0_lt, hW1_lt, h2W1_lt, h2W1sq_lt, h7W1_lt, hnw_lt, hM0nw_lt,
    hstW_lt, h1_ws, hwk_pos, hpr_le_wk, hch_le_wk, hws_pr, hws_le⟩ := bkStepDims_bounds hwk_v
  generalize hM_def : bkMaxNodes W = M0 at hM_eq hstW_eq hM0_lt hM0nw_lt
  generalize hstW_def : bkStateWords tw W = stW0 at hstW_eq hstW_lt
  have hz_ge : stW0 + bkWorkScrWords tw W ≤ bkCheckZScrWords tw W := by
    rw [← hstW_def]; unfold bkCheckZScrWords; wr_omega
  have hsplit_z : Assn.block ptail (bkCheckZScrWords tw W) =
      Assn.block ptail stW0 * Assn.block (ptail + stW0) (bkWorkScrWords tw W) *
      Assn.block (ptail + (stW0 + bkWorkScrWords tw W))
        (bkCheckZScrWords tw W - (stW0 + bkWorkScrWords tw W)) := by
    rw [block_prefix_split ptail (stW0 + bkWorkScrWords tw W) (bkCheckZScrWords tw W) hz_ge, Assn.block_add]
  have hpwork_ws : ptail + stW0 < 2 ^ ws := by wr_omega
  have hbuf_len : bufY.length = bkStateWords tw W := hzt.1
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step; sep_step
  sep_apply hsplit_z
  sep_step -- ok := validWrapP
  sep_step -- if ok == 1
  · have hval_ok : BufValid bufY tw W B.card := by by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
    obtain ⟨qY, hqY_eq, hqY_val⟩ := (bufValid_iff_exists_encodeBKState hzt).mp hval_ok
    sep_apply (congrArg (Assn.list pqCand) hqY_eq)
    sep_apply (block_prefix_split (ptail + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk)
    sep_apply (show Assn.block ptail stW0 = Assn.block ptail (bkStateWords tw W) from by rw [hstW_def])
    sep_step; sep_step from ⟨tw, W, qY, B, Y, 0⟩ -- projP
    sep_apply (block_prefix_split (ptail + stW0) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk).symm
    generalize hqP_def : projectCharModel tw W (decide (0 ≠ 0)) qY B Y hY hqY_val = qP
    have hqP_eq : qP = projectCharModel tw W false qY B Y hY hqY_val := by rw [← hqP_def]; rfl
    sep_apply (block_prefix_split (ptail + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk)
    sep_step; sep_step from ⟨tw, W, qs1, qP⟩ -- hasLeP
    sep_apply (block_prefix_split (ptail + stW0) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk).symm
    have hproj_len : (encodeBKState tw W qP).length = stW0 := by rw [← hstW_def]; exact encodeBKState_length tw W qP
    sep_apply (Assn.list_le_block (a := ptail) hproj_len)
    sep_apply hsplit_z.symm
    sep_step -- if ok == 1 (hasLeP)
    · have hle_S1 : ∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qY B Y hY hqY_val) :=
        (bkProjHasLe_iff hY hqY_val hrep1).mp (by
          rw [← hqP_eq]; by_contra hno; rw [ite_eq_right hno] at hok_1; wr_omega)
      have hctxZ_fold : Assn.list pqCand (encodeBKState tw W qY) *
          Assn.list a1 (subIndicator W B Z) * Assn.list a4 (encodeBKStateList tw W qs2) =
          bkCheckZCase.ctxAssn ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ (pqCand, a1, a4, a5, 0, 0) := by
        simp [bkCheckZCase, h_1]
      sep_apply hctxZ_fold
      sep_apply (show Assn.block ptail (bkCheckZScrWords tw W) =
        Assn.block ptail (bkTrunkScrWords bkCheckZCase.tailW
          (bkCheckZCase.tw ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)
          (bkCheckZCase.W ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)) from by rw [bkCheckZScrWords_eq_trunk]; rfl)
      have hws_z : bkStateWords (bkCheckZCase.tw ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)
            (bkCheckZCase.W ⟨tw, W, qB, qY, B, Z, qs2, S2⟩) +
          bkTrunkScrWords bkCheckZCase.tailW (bkCheckZCase.tw ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)
            (bkCheckZCase.W ⟨tw, W, qB, qY, B, Z, qs2, S2⟩) + 64 < 2 ^ ws := by
        change bkStateWords tw W + bkTrunkScrWords bkCheckZCase.tailW tw W + 64 < 2 ^ ws
        rw [← bkCheckZScrWords_eq_trunk]; exact hws
      have hcv_z : bkCheckZCase.ctxValid ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ := ⟨hZ, hqB, hqY_val, hrep2⟩
      sep_step; sep_step from ⟨tw, W, qB, qY, B, Z, qs2, S2⟩ with hok_2 -- checkZP
      sep_apply (show Assn.block ptail (bkTrunkScrWords bkCheckZCase.tailW
          (bkCheckZCase.tw ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)
          (bkCheckZCase.W ⟨tw, W, qB, qY, B, Z, qs2, S2⟩)) =
        Assn.block ptail (bkCheckZScrWords tw W) from by rw [bkCheckZScrWords_eq_trunk]; rfl)
      sep_apply hctxZ_fold.symm
      sep_apply (congrArg (Assn.list pqCand) hqY_eq.symm)
      sep_apply hctxYZ_eq
      sep_apply htailYZ_eq
      dsimp only [bkCheckZCase] at hok_2
      sep_step -- if ok == 1 (checkZP)
      · have hhasZ : BKHasJoinZ B Z S2 hZ qB qY := by
          by_cases hex : ∃ hZ' : Z ⊆ B, BKHasJoinZ B Z S2 hZ' qB qY
          · exact hex.2
          · simp only [hex, ↓reduceIte] at hok_2
            exact absurd (hok_2.symm.trans hcond_2) Nat.zero_ne_one
        have hret1 : (1 : ℕ) = if bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY then 1 else 0 :=
          (ite_eq_left ⟨hY, hZ, qY, hqY_val, hqY_eq, hle_S1, hhasZ⟩).symm
        sep_step
      · have hnot_z : ¬ BKHasJoinZ B Z S2 hZ qB qY := fun hhasZ => by
          have hex : ∃ hZ' : Z ⊆ B, BKHasJoinZ B Z S2 hZ' qB qY := ⟨hZ, hhasZ⟩
          simp only [hex, ↓reduceIte] at hok_2
          exact hcond_2 hok_2
        have hmiss : ¬ bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY := by
          rintro ⟨_, _, qY', _, heq', _, hz'⟩
          obtain rfl : qY = qY' := encodeBKState_injective tw W (hqY_eq.symm.trans heq')
          exact hnot_z hz'
        have hret0 : (0 : ℕ) = if bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY then 1 else 0 :=
          (ite_eq_right hmiss).symm
        sep_step; sep_step
    · have hnot_le : ¬ ∃ q₁ ∈ S1, BKCharLe q₁ (projectChar tw W false qY B Y hY hqY_val) := fun h => by
        have hrel := (bkProjHasLe_iff hY hqY_val hrep1).mpr h
        rw [← hqP_eq] at hrel; rw [ite_eq_left hrel] at hok_1; wr_omega
      have hmiss : ¬ bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY := by
        rintro ⟨_, _, qY', _, heq', hle', _⟩
        obtain rfl : qY = qY' := encodeBKState_injective tw W (hqY_eq.symm.trans heq')
        exact hnot_le hle'
      have hret0 : (0 : ℕ) = if bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY then 1 else 0 :=
        (ite_eq_right hmiss).symm
      sep_apply (congrArg (Assn.list pqCand) hqY_eq.symm)
      sep_apply hctxYZ_eq
      sep_apply htailYZ_eq
      sep_step; sep_step
  · have hnot_val : ¬ BufValid bufY tw W B.card := fun hv' => by rw [ite_eq_left hv'] at hok; wr_omega
    have hmiss : ¬ bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY := by
      rintro ⟨_, _, qY', hqY', heq', _, _⟩
      exact hnot_val ((bufValid_iff_exists_encodeBKState hzt).mpr ⟨qY', heq', hqY'⟩)
    have hret0 : (0 : ℕ) = if bkCheckYZCase.stepHit ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ bufY then 1 else 0 :=
      (ite_eq_right hmiss).symm
    sep_apply hsplit_z.symm
    sep_apply hctxYZ_eq
    sep_apply htailYZ_eq
    sep_step; sep_step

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
  let Ts : bkCheckYZCase.Ctx → ℕ := fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ =>
    Tstep tw W B.card qs1.length qs2.length
  have hstep' : Meets ws prog stepP ((bkTrunkStepSpec bkCheckYZCase ws).withCost fun x _ => Ts x.1) := by
    obtain ⟨body, hbp, ht⟩ := hstep
    exact ⟨body, hbp, fun ⟨⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩, buf⟩ args =>
      ht ⟨tw, W, qB, buf, B, Y, Z, qs1, S1, qs2, S2⟩ args⟩
  have hm := (bkTrunkSearch_meets bkCheckYZCase (Tstep := Ts) hp hcs hfill hsb hls hstep' hodo
    hfill_mono hsb_mono hls_mono hodo_mono).withCost_mono (T' := fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ _ =>
      let M := bkMaxNodes W
      let Lmax := M * (2 * tw + 4)
      let Pmax := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
      let step := Tls tw M + Tstep tw W B.card qs1.length qs2.length + Todo Lmax + 120
      Tcs (bkStateWords tw W) + Tfill Lmax + Tsb tw M + Pmax * step + 180)
    (fun ⟨_, _, _, _, _, _, _, _, _, _⟩ _ => by dsimp only [bkCheckYZCase, Ts]; wr_omega)
  obtain ⟨body, hbp, ht⟩ := hm
  refine ⟨body, hbp, fun ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ args =>
    (ht ⟨tw, W, qB, B, Y, Z, qs1, S1, qs2, S2⟩ args).conseq (fun ρ => ?_) (fun o ρ => ?_)⟩
  · simp only [Spec.withCost, bkCheckYZSpec, bkTrunkSearchSpec, bkCheckYZCase, bkTrunkScrWords,
      bkCheckYZScrWords, Assn.iSup_mul]
    refine le_trans (Assn.mul_le_mul_of_le le_rfl (iSup_le fun pqB => iSup_le fun psubY =>
      iSup_le fun psubZ => iSup_le fun pS1 => iSup_le fun pS2 => iSup_le fun pscrYZ => ?_))
      (Assn.le_mul_gc _)
    refine le_trans ?_ (le_iSup_of_le pqB (le_iSup_of_le psubY (le_iSup_of_le psubZ
      (le_iSup_of_le pS1 (le_iSup_of_le qs1.length (le_iSup_of_le pS2
      (le_iSup_of_le qs2.length (le_iSup_of_le pscrYZ le_rfl))))))))
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]; rintro ⟨hargs, hY, hZ, hqB, h1, h2, hws⟩
    simp only [hargs, hY, hZ, hqB, h1, h2, hws, and_self, Assn.pure_true, one_mul]
    exact le_rfl
  · simp only [Spec.withCost, bkCheckYZSpec, bkTrunkSearchSpec, bkCheckYZCase, bkTrunkScrWords,
      bkCheckYZScrWords, Assn.iSup_mul]
    refine iSup_le fun pqB => iSup_le fun a0 => iSup_le fun a1 => iSup_le fun a2 =>
      iSup_le fun a3 => iSup_le fun a4 => iSup_le fun a5 => iSup_le fun pscrYZ => ?_
    calc _ = ⌜args = [pqB, tw, W, B.card, a0, a1, a2, a3, a4, a5, pscrYZ] ∧
              o.value = if ∃ (hY : Y ⊆ B) (hZ : Z ⊆ B), BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0⌝ *
            (⌜a3 = qs1.length ∧ a5 = qs2.length⌝ *
              (Assn.list pqB (encodeBKState tw W qB) * Assn.list a0 (subIndicator W B Y) *
                Assn.list a1 (subIndicator W B Z) * Assn.list a2 (encodeBKStateList tw W qs1) *
                Assn.list a4 (encodeBKStateList tw W qs2) *
                Assn.block pscrYZ (bkStateWords tw W + 2 * bkMaxNodes W * (2 * tw + 4) + bkCheckZScrWords tw W))) := by ac_rfl
      _ ≤ _ := by
        rw [Assn.pure_mul_le]; rintro ⟨hargs, hr⟩
        rw [Assn.pure_mul_le]; rintro ⟨rfl, rfl⟩
        refine le_trans ?_ (le_iSup_of_le pqB (le_iSup_of_le a0 (le_iSup_of_le a1
          (le_iSup_of_le a2 (le_iSup_of_le a4 (le_iSup_of_le pscrYZ le_rfl))))))
        have hr' : ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), o.value = if BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0 := by
          intro hY hZ; rw [hr]; congr 1; exact propext ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hY, hZ, h⟩⟩
        rw [show (⌜args = [pqB, tw, W, B.card, a0, a1, a2, qs1.length, a4, qs2.length, pscrYZ] ∧
          ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), o.value = if BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0⌝ : Assn) = 1
          by rw [show (args = [pqB, tw, W, B.card, a0, a1, a2, qs1.length, a4, qs2.length, pscrYZ] ∧
            ∀ (hY : Y ⊆ B) (hZ : Z ⊆ B), o.value = if BKHasJoinYZ B Y Z S1 S2 hY hZ qB then 1 else 0) ↔ True
            from iff_true_intro ⟨hargs, hr'⟩]; exact Assn.pure_true, one_mul]
        exact Assn.le_mul_gc _

end BKCheckYZ

end MinorDecomp.Dyn
