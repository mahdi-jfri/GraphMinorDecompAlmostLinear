module

public import MinorDecomp.Dyn.WramBKTrans
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Single-Candidate Step (`bkEnumStep`) for `bkEnumSize`

Implements and verifies `bkEnumStep` (`bkEnumStep_meets`), testing a single
`m`-node encoding `bkBufOfActive tw W m cur`, projecting hits (`addCost = 1`), and inserting online
into `pOut` (`[Dyn2023, Lemma A.3]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section BKEnumStep

/-- Single-candidate step of `bkEnumSize`: checks `pqB` with `checkCandP`, and on a hit projects
(`addCost = 1`) into `pqProj` and inserts online into `pOut`. -/
wram_def bkEnumStep (checkCandP projP insertP : ℕ)
    (arity, pqB, tw, W, b, padj, psubX, psubY, psubZ, pS1, len1, pS2, len2, pOut, lenOut, pscrYZ, pqProj, pwork) {
  ok := checkCandP(arity, pqB, tw, W, b, padj, psubY, psubZ, pS1, len1, pS2, len2, pscrYZ)
  if ok == 1 {
    _r := projP(pqB, tw, W, 1, psubX, pqProj, pwork)
    lenOut := insertP(pOut, lenOut, pqProj, tw, W, pwork)
  }
  return lenOut
}

lemma bkBufOfActive_zeroTail_step {tw W m : ℕ} {cur : List ℕ}
    (hmM : m ≤ bkMaxNodes W) (hcur : cur.length = m * bkNodeWords tw W) :
    BufZeroTail (bkBufOfActive tw W m cur) tw W := by
  refine ⟨bkBufOfActive_length tw W m hmM hcur, fun i hiM him r hr => ?_⟩
  have hm_eq : (bkBufOfActive tw W m cur).getD 0 0 = m := by simp [bkBufOfActive]
  rw [hm_eq] at him
  have hlt : 1 + i * bkNodeWords tw W + r < (bkBufOfActive tw W m cur).length := by
    rw [bkBufOfActive_length tw W m hmM hcur]; unfold bkStateWords
    have hmul : (i + 1) * bkNodeWords tw W ≤ bkMaxNodes W * bkNodeWords tw W :=
      Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.succ_mul] at hmul; wr_omega
  rw [List.getD_eq_getElem _ 0 hlt]
  simp only [bkBufOfActive]
  rw [List.getElem_append_right (by simp [hcur]; have := Nat.mul_le_mul_right (bkNodeWords tw W) him; wr_omega)]
  exact List.getElem_replicate _

/-- Cost upper bound of a single `bkEnumStep` call. -/
def bkEnumStepCost (tw W b len1 len2 : ℕ) : ℕ :=
  let M := bkMaxNodes W
  bkCheckCandCost tw W b len1 len2 +
    (bkMaxStates tw W + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) +
    bkStateWords tw W + 1

noncomputable def bkEnumStepSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, ℕ × ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List ℕ × List (BKState tw W) × ℕ) where
  pre := fun ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, cur, qsOut, capOut⟩ args =>
    ⨆ (pqB : ℕ) (padj : ℕ) (psubX : ℕ) (psubY : ℕ) (psubZ : ℕ)
      (pS1 : ℕ) (pS2 : ℕ) (pOut : ℕ) (pscrYZ : ℕ),
      let bs := bkOdoBounds tw W B.card m
      ⌜args = [arity, pqB, tw, W, B.card, padj, psubX, psubY, psubZ,
          pS1, qs1.length, pS2, qs2.length, pOut, qsOut.length,
          pscrYZ, pscrYZ, pscrYZ + bkStateWords tw W] ∧
        m ≤ bkMaxNodes W ∧ B.card ≤ W + 1 ∧ X ⊆ B ∧ Y ⊆ B ∧ Z ⊆ B ∧
        OdoValid cur bs ∧
        BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2 ∧
        (∀ (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B),
          BKStateSetRep qsOut (bkTargetSetStep arity B X Y Z J S1 S2 hX hY hZ m (odoVal cur bs))) ∧
        bkMaxStates tw W ≤ capOut ∧
        capOut * bkStateWords tw W + bkEvalScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqB (bkBufOfActive tw W m cur) *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubX (subIndicator W B X) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.list pOut (encodeBKStateList tw W qsOut) *
        Assn.block (pOut + qsOut.length * bkStateWords tw W) ((capOut - qsOut.length) * bkStateWords tw W) *
        Assn.block pscrYZ (bkCheckYZScrWords tw W)
  post := fun ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, cur, qsOut, capOut⟩ args lenOut =>
    ⨆ (pqB : ℕ) (padj : ℕ) (psubX : ℕ) (psubY : ℕ) (psubZ : ℕ)
      (pS1 : ℕ) (pS2 : ℕ) (pOut : ℕ) (pscrYZ : ℕ) (qsNext : List (BKState tw W)),
      let bs := bkOdoBounds tw W B.card m
      ⌜args = [arity, pqB, tw, W, B.card, padj, psubX, psubY, psubZ,
          pS1, qs1.length, pS2, qs2.length, pOut, qsOut.length,
          pscrYZ, pscrYZ, pscrYZ + bkStateWords tw W] ∧
        lenOut = qsNext.length ∧
        (∀ (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B),
          BKStateSetRep qsNext (bkTargetSetStep arity B X Y Z J S1 S2 hX hY hZ m (odoVal cur bs + 1)))⌝ *
        Assn.list pqB (bkBufOfActive tw W m cur) *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubX (subIndicator W B X) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.list pOut (encodeBKStateList tw W qsNext) *
        Assn.block (pOut + qsNext.length * bkStateWords tw W) ((capOut - qsNext.length) * bkStateWords tw W) *
        Assn.block pscrYZ (bkCheckYZScrWords tw W)

set_option maxHeartbeats 800000 in
theorem bkEnumStep_meets {ws : ℕ} {prog : Program}
    {f checkCandP projP insertP : ℕ}
    {Tcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Tpr : ℕ → ℕ → ℕ} {Tins : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkEnumStep checkCandP projP insertP))
    (hcc : Meets ws prog checkCandP ((bkCheckCandSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, qs1, _, qs2, _⟩ _ =>
      Tcc tw W B.card qs1.length qs2.length))
    (hpr : Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ => Tpr tw W))
    (hins : Meets ws prog insertP ((bkSetInsertSpec ws).withCost fun ⟨tw, W, qs, _, _⟩ _ => Tins tw W qs.length))
    (hins_mono : ∀ tw W l1 l2, l1 ≤ l2 → Tins tw W l1 ≤ Tins tw W l2) :
    Meets ws prog f ((bkEnumStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _, _⟩ _ =>
      Tcc tw W B.card qs1.length qs2.length + Tpr tw W + Tins tw W (bkMaxStates tw W) + 80) := by
  sep_enter ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, cur, qsOut, capOut⟩ with
    hmM hbW hX hY hZ hcur_val hrep1 hrep2 hrepCur' hcapOut hws
  sep_words
  have hrepCur := hrepCur' hX hY hZ
  have hcur_len_m : cur.length = m * bkNodeWords tw W := by
    rw [hcur_val.1, bkOdoBounds_length]
  have hbuf_zt : BufZeroTail (bkBufOfActive tw W m cur) tw W := bkBufOfActive_zeroTail_step hmM hcur_len_m
  have hbuf_len : (bkBufOfActive tw W m cur).length = bkStateWords tw W := hbuf_zt.1
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hqs_le : qsOut.length ≤ bkMaxStates tw W := bkStateSetRep_length_le hrepCur
  have hTins_le : Tins tw W qsOut.length ≤ Tins tw W (bkMaxStates tw W) := hins_mono tw W _ _ hqs_le
  have hyz_ge : bkStateWords tw W + bkWorkScrWords tw W ≤ bkCheckYZScrWords tw W := by
    unfold bkCheckYZScrWords bkCheckZScrWords; wr_omega
  have hsplit_yz : Assn.block pscrYZ (bkCheckYZScrWords tw W) =
      Assn.block pscrYZ (bkStateWords tw W) *
      Assn.block (pscrYZ + bkStateWords tw W) (bkWorkScrWords tw W) *
      Assn.block (pscrYZ + (bkStateWords tw W + bkWorkScrWords tw W))
        (bkCheckYZScrWords tw W - (bkStateWords tw W + bkWorkScrWords tw W)) := by
    rw [block_prefix_split pscrYZ (bkStateWords tw W + bkWorkScrWords tw W) (bkCheckYZScrWords tw W) hyz_ge,
      Assn.block_add]
  have hpr_le_wk : bkProjScratchWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hch_le_wk : bkCharScrWords tw W ≤ bkWorkScrWords tw W := by unfold bkWorkScrWords; wr_omega
  have hws_cc : bkStateWords tw W + bkCheckYZScrWords tw W + 64 < 2 ^ ws := by
    unfold bkEvalScrWords at hws; wr_omega
  have hws_pr : bkStateWords tw W + bkProjScratchWords tw W + 64 < 2 ^ ws := by
    unfold bkEvalScrWords bkCheckYZScrWords bkCheckZScrWords bkWorkScrWords at hws; wr_omega
  have hws_ins : capOut * bkStateWords tw W + bkCharScrWords tw W + 64 < 2 ^ ws := by
    unfold bkEvalScrWords bkCheckYZScrWords bkCheckZScrWords bkWorkScrWords at hws; wr_omega
  sep_step from ⟨tw, W, arity, bkBufOfActive tw W m cur, B, Y, Z, J, qs1, S1, qs2, S2⟩ with hok -- checkCandP
  sep_step -- if ok == 1
  · have hex : ∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
        bkBufOfActive tw W m cur = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB := by
      by_contra hno; have h0 := hok hY hZ; rw [ite_eq_right hno] at h0; wr_omega
    rcases hex with ⟨qB, hqB, hqB_eq, hcand⟩
    sep_apply (congrArg (Assn.list pqB) hqB_eq)
    sep_apply hsplit_yz
    sep_apply (block_prefix_split (pscrYZ + bkStateWords tw W) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk)
    sep_step -- seq_assoc
    sep_step from ⟨tw, W, qB, B, X, 1⟩ -- projP(addCost = 1)
    sep_apply (block_prefix_split (pscrYZ + bkStateWords tw W) (bkProjScratchWords tw W) (bkWorkScrWords tw W) hpr_le_wk).symm
    generalize hqP_def : projectCharModel tw W (decide (1 ≠ 0)) qB B X hX hqB = qP
    have hqP_eq : qP = projectCharModel tw W true qB B X hX hqB := by rw [← hqP_def]; rfl
    have hpw_cur : qsOut.Pairwise (fun a b => ¬ BKCharIso a b) := hrepCur.2.2
    sep_apply (block_prefix_split (pscrYZ + bkStateWords tw W) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk)
    sep_step from ⟨tw, W, qsOut, qP, capOut⟩ -- insertP
    sep_apply (block_prefix_split (pscrYZ + bkStateWords tw W) (bkCharScrWords tw W) (bkWorkScrWords tw W) hch_le_wk).symm
    sep_apply (Assn.list_le_block (a := pscrYZ) (encodeBKState_length tw W qP))
    sep_apply hsplit_yz.symm
    sep_apply (congrArg (Assn.list pqB) hqB_eq.symm)
    have hrep_succ : ∀ (hX' : X ⊆ B) (hY' : Y ⊆ B) (hZ' : Z ⊆ B),
        BKStateSetRep (if ∃ q ∈ qsOut, BKCharIso q qP then qsOut else qsOut ++ [qP])
          (bkTargetSetStep arity B X Y Z J S1 S2 hX' hY' hZ' m (odoVal cur (bkOdoBounds tw W B.card m) + 1)) := by
      intro _ _ _
      rw [bkTargetSetStep_succ_hit hqB hcur_val hqB_eq hcand, hqP_eq]
      exact bkStateSetRep_insert_projectModel hX hqB hrepCur
    sep_step -- return lenOut
  · have hmiss : ∀ (qB : BKState tw W) (hqB : qB.IsValid B.card),
        bkBufOfActive tw W m cur = encodeBKState tw W qB →
        ¬ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB := by
      intro qB hqB heq hcand
      have hyes : ∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
          bkBufOfActive tw W m cur = encodeBKState tw W qB ∧ BKCandPred arity B Y Z J S1 S2 hY hZ qB hqB :=
        ⟨qB, hqB, heq, hcand⟩
      have h1 := hok hY hZ; rw [ite_eq_left hyes] at h1; exact hcond h1
    sep_step -- skip
    have hrep_succ : ∀ (hX' : X ⊆ B) (hY' : Y ⊆ B) (hZ' : Z ⊆ B),
        BKStateSetRep qsOut
          (bkTargetSetStep arity B X Y Z J S1 S2 hX' hY' hZ' m (odoVal cur (bkOdoBounds tw W B.card m) + 1)) := by
      intro _ _ _
      rw [bkTargetSetStep_succ_miss hcur_val hmiss]
      exact hrepCur
    sep_step -- return lenOut

end BKEnumStep

end MinorDecomp.Dyn
