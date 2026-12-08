module

public import MinorDecomp.Dyn.WramBKEnumSize
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Transition Evaluator and Deterministic Module `bkTransMod` for `bkAutomatonDet`

Completes the verified deterministic Word-RAM implementation of `bkAutomatonDet tw W`
(`[Dyn2023, Lemma A.3]`): outer driver `bkEval` looping `m = 0, …, bkMaxNodes W` via `bkEnumSize`,
and the module `bkTransMod` of the transition and evaluation procedures.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical


section BKEvalDriver

/-- Outer driver looping `m = 0, …, bkMaxNodes W` via `bkEnumSize`: computes a `BKStateSetRep`
of `bkTargetSet arity B X Y Z J S₁ S₂ hX hY hZ`, unifying `init` (`arity = 0`), 1-child
`trans` (`arity = 1`), and 2-child `trans` (`arity = 2`) of `bkAutomatonDet tw W`. -/
wram_def bkEval (enumSizeP : ℕ)
    (arity, tw, W, b, padj, psubX, psubY, psubZ, pS1, len1, pS2, len2, pOut, pscrEval) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  lim := M + 1
  lenOut := 0
  m := 0
  while m < lim {
    lenOut := enumSizeP(arity, tw, W, b, m, padj, psubX, psubY, psubZ, pS1, len1, pS2, len2, pOut, lenOut, pscrEval)
    m := m + 1
  }
  return lenOut
}

noncomputable def bkEvalSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) × ℕ) where
  pre := fun ⟨tw, W, arity, B, X, Y, Z, J, qs1, S1, qs2, S2, capOut⟩ args =>
    ⨆ (padj : ℕ) (psubX : ℕ) (psubY : ℕ) (psubZ : ℕ)
      (pS1 : ℕ) (pS2 : ℕ) (pOut : ℕ) (pscrEval : ℕ),
      ⌜args = [arity, tw, W, B.card, padj, psubX, psubY, psubZ,
          pS1, qs1.length, pS2, qs2.length, pOut, pscrEval] ∧
        B.card ≤ W + 1 ∧ X ⊆ B ∧ Y ⊆ B ∧ Z ⊆ B ∧
        BKStateSetRep qs1 S1 ∧ BKStateSetRep qs2 S2 ∧
        bkMaxStates tw W ≤ capOut ∧
        capOut * bkStateWords tw W + bkEvalScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubX (subIndicator W B X) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.block pOut (capOut * bkStateWords tw W) *
        Assn.block pscrEval (bkEvalScrWords tw W)
  post := fun ⟨tw, W, arity, B, X, Y, Z, J, qs1, S1, qs2, S2, capOut⟩ args lenOut =>
    ⨆ (padj : ℕ) (psubX : ℕ) (psubY : ℕ) (psubZ : ℕ)
      (pS1 : ℕ) (pS2 : ℕ) (pOut : ℕ) (pscrEval : ℕ) (qsOut : List (BKState tw W)),
      ⌜args = [arity, tw, W, B.card, padj, psubX, psubY, psubZ,
          pS1, qs1.length, pS2, qs2.length, pOut, pscrEval] ∧
        lenOut = qsOut.length ∧
        (∀ (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B),
          BKStateSetRep qsOut (bkTargetSet arity B X Y Z J S1 S2 hX hY hZ))⌝ *
        Assn.list padj (encodeBndAdj B J) *
        Assn.list psubX (subIndicator W B X) *
        Assn.list psubY (subIndicator W B Y) *
        Assn.list psubZ (subIndicator W B Z) *
        Assn.list pS1 (encodeBKStateList tw W qs1) *
        Assn.list pS2 (encodeBKStateList tw W qs2) *
        Assn.list pOut (encodeBKStateList tw W qsOut) *
        Assn.block (pOut + qsOut.length * bkStateWords tw W) ((capOut - qsOut.length) * bkStateWords tw W) *
        Assn.block pscrEval (bkEvalScrWords tw W)

/-- Bundled `while`-loop invariant for `bkEval`. -/
private irreducible_def BKEvalInv {tw W : ℕ} (arity : ℕ)
    (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ)) (S1 S2 : Finset (BKState tw W))
    (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B)
    (m : ℕ) (qsOut : List (BKState tw W)) : Prop :=
  m ≤ bkMaxNodes W + 1 ∧
  BKStateSetRep qsOut (bkTargetSetLt arity B X Y Z J S1 S2 hX hY hZ m)

set_option maxHeartbeats 1000000 in
theorem bkEval_meets {ws : ℕ} {prog : Program} {f enumSizeP : ℕ}
    {Tes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkEval enumSizeP))
    (hes : Meets ws prog enumSizeP ((bkEnumSizeSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _⟩ _ =>
      Tes tw W B.card qs1.length qs2.length)) :
    Meets ws prog f ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
      (bkMaxNodes W + 1) * (Tes tw W B.card qs1.length qs2.length + 80) + 80) := by
  sep_enter ⟨tw, W, arity, B, X, Y, Z, J, qs1, S1, qs2, S2, capOut⟩ with
    hbW hX hY hZ hrep1 hrep2 hcapOut hws
  sep_words
  let M0 := bkMaxNodes W
  have hM0_def : bkMaxNodes W = M0 := rfl
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hcap_out_pos : 1 ≤ capOut := le_trans (bkMaxStates_pos tw W) hcapOut
  have hstW_le : bkStateWords tw W ≤ capOut * bkStateWords tw W := Nat.le_mul_of_pos_left _ hcap_out_pos
  have hM_le_stW : M0 ≤ bkStateWords tw W := by rw [← hM0_def]; exact bkMaxNodes_le_stateWords tw W
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_omega
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hlim_lt : M0 + 1 < 2 ^ ws := by wr_omega
  sep_step; rw [hM_eq] at hM; subst M
  sep_step -- lim := M0 + 1
  sep_step -- lenOut := 0
  sep_step -- m := 0
  generalize hstepC_def : Tes tw W B.card qs1.length qs2.length + 80 = stepC
  sep_apply (show Assn.block pOut (capOut * bkStateWords tw W) =
    Assn.list pOut (encodeBKStateList tw W ([] : List (BKState tw W))) *
    Assn.block (pOut + ([] : List (BKState tw W)).length * bkStateWords tw W)
      ((capOut - ([] : List (BKState tw W)).length) * bkStateWords tw W) from by
    simp [encodeBKStateList])
  sep_while (fun st : ℕ × List (BKState tw W) =>
    (⟨[arity, tw, W, B.card, padj, psubX, psubY, psubZ,
        pS1, qs1.length, pS2, qs2.length, pOut, pscrEval,
        M0, M0 + 1, st.2.length, st.1],
      BKEvalInv arity B X Y Z J S1 S2 hX hY hZ st.1 st.2,
      (M0 + 1 - st.1) * stepC + 12,
      [Assn.list padj (encodeBndAdj B J),
       Assn.list psubX (subIndicator W B X),
       Assn.list psubY (subIndicator W B Y),
       Assn.list psubZ (subIndicator W B Z),
       Assn.list pS1 (encodeBKStateList tw W qs1),
       Assn.list pS2 (encodeBKStateList tw W qs2),
       Assn.list pOut (encodeBKStateList tw W st.2),
       Assn.block (pOut + st.2.length * bkStateWords tw W) ((capOut - st.2.length) * bkStateWords tw W),
       Assn.block pscrEval (bkEvalScrWords tw W)]⟩ : SInv))
    (fun st => M0 + 1 - st.1)
    from (0, [])
    with ⟨m, qsOut⟩
  · rw [BKEvalInv_def] at hinv
    rcases hinv with ⟨hm_le, hrepCur⟩
    have hm_lt : m < M0 + 1 := by wr_omega
    have hmM : m ≤ bkMaxNodes W := by wr_omega
    have hm1_lt : m + 1 < 2 ^ ws := by wr_omega
    have hrep_all : ∀ (hX' : X ⊆ B) (hY' : Y ⊆ B) (hZ' : Z ⊆ B),
        BKStateSetRep qsOut (bkTargetSetLt arity B X Y Z J S1 S2 hX' hY' hZ' m) :=
      fun _ _ _ => hrepCur
    sep_step from ⟨tw, W, arity, m, B, X, Y, Z, J, qs1, S1, qs2, S2, qsOut, capOut⟩ with hrepNext hlenOut' -- enumSizeP
    subst hlenOut'
    have hinv_next : BKEvalInv arity B X Y Z J S1 S2 hX hY hZ (m + 1) qsOut_1 := by
      rw [BKEvalInv_def]; exact ⟨by wr_omega, hrepNext hX hY hZ⟩
    sep_step -- m := m + 1
  · -- Loop exit (`m ≥ M0 + 1`, so `m = M0 + 1`)
    rw [BKEvalInv_def] at hinv
    rcases hinv with ⟨hm_le, hrepFull⟩
    have hm_eq : m = bkMaxNodes W + 1 := by wr_omega
    rw [hm_eq, bkTargetSetLt_full] at hrepFull
    have hret : ∀ (hX' : X ⊆ B) (hY' : Y ⊆ B) (hZ' : Z ⊆ B),
        BKStateSetRep qsOut (bkTargetSet arity B X Y Z J S1 S2 hX' hY' hZ') :=
      fun _ _ _ => hrepFull
    sep_step -- return lenOut
  · -- Entry credits
    rw [← hstepC_def, ← hM0_def]; push_cast; wr_linarith
  · -- Entry `BKEvalInv`
    rw [BKEvalInv_def, bkTargetSetLt_zero]
    exact ⟨by wr_omega, by simp [BKStateSetRep]⟩

/-- Direct corollary: `arity = 0` of `bkEvalSpec.post` represents `(bkAutomatonDet tw W).init BG`. -/
theorem bkEval_init_rep {tw W : ℕ} {BG : BoundariedGraph} (hX : BG.bnd ⊆ BG.verts)
    {qsOut : List (BKState tw W)}
    (h : BKStateSetRep qsOut (bkTargetSet 0 BG.verts BG.bnd ∅ ∅ (bgEdgeFinset BG) ∅ ∅
      hX (Finset.empty_subset _) (Finset.empty_subset _))) :
    BKStateSetRep qsOut ((bkAutomatonDet tw W).init BG) := by
  rwa [← bkTargetSet_zero_eq_init BG hX]

/-- Direct corollary: `arity = 1` of `bkEvalSpec.post` represents
`(bkAutomatonDet tw W).trans B X Y Z J S₁ none`. -/
theorem bkEval_trans1_rep {tw W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {S₁ : Finset (BKState tw W)} (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B)
    {qsOut : List (BKState tw W)}
    (h : BKStateSetRep qsOut (bkTargetSet 1 B X Y Z J S₁ ∅ hX hY hZ)) :
    BKStateSetRep qsOut ((bkAutomatonDet tw W).trans B X Y Z J S₁ none) := by
  rwa [← bkTargetSet_one_eq_trans1 hX hY hZ]

/-- Direct corollary: `arity = 2` of `bkEvalSpec.post` represents
`(bkAutomatonDet tw W).trans B X Y Z J S₁ (some S₂)`. -/
theorem bkEval_trans2_rep {tw W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {S₁ S₂ : Finset (BKState tw W)} (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B)
    {qsOut : List (BKState tw W)}
    (h : BKStateSetRep qsOut (bkTargetSet 2 B X Y Z J S₁ S₂ hX hY hZ)) :
    BKStateSetRep qsOut ((bkAutomatonDet tw W).trans B X Y Z J S₁ (some S₂)) := by
  rwa [← bkTargetSet_two_eq_trans2 hX hY hZ]

end BKEvalDriver

/-! ## Section 3: Composed Deterministic Module `bkTransMod` -/

section BKFullModule

/-- Module of BK automaton transition and evaluation procedures. -/
def bkTransMod : Module String :=
  ⟨[
    ("bkCheckValidWrap", fun i => bkCheckValidWrap (i "bkCheckValid")),
    ("bkJoinSameWrap", fun i => bkJoinSameWrap (i "bkJoinSame")),
    ("bkCheckZStep", fun i => bkCheckZStep (i "bkCheckValidWrap") (i "bkJoinSameWrap")
      (i "bkProject") (i "bkSetHasLe")),
    ("bkCheckZ", fun i => bkCheckZ (i "copySlice") (i "fill") (i "bkFillSeqOdoBounds")
      (i "bkLoadSeqs") (i "bkCheckZStep") (i "odoNext")),
    ("bkCheckYZStep", fun i => bkCheckYZStep (i "bkCheckValidWrap") (i "bkProject")
      (i "bkSetHasLe") (i "bkCheckZ")),
    ("bkCheckYZ", fun i => bkCheckYZ (i "copySlice") (i "fill") (i "bkFillSeqOdoBounds")
      (i "bkLoadSeqs") (i "bkCheckYZStep") (i "odoNext")),
    ("bkCheckCand", fun i => bkCheckCand (i "bkCheckValidWrap") (i "bkEdgesCov")
      (i "bkProject") (i "bkSetHasLe") (i "bkCheckYZ")),
    ("bkEnumStep", fun i => bkEnumStep (i "bkCheckCand") (i "bkProject") (i "bkSetInsert")),
    ("bkEnumSize", fun i => bkEnumSize (i "fill") (i "bkFillOdoBounds") (i "bkEnumStep") (i "odoNext")),
    ("bkEval", fun i => bkEval (i "bkEnumSize"))
  ]⟩

theorem bkTransMod_noRand : bkTransMod.NoRand := by
  wram_no_rand

end BKFullModule

end MinorDecomp.Dyn
