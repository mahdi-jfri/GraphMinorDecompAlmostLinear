module

public import MinorDecomp.Dyn.WramZetaDPMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Node `zetaDP` Transition Loops (`zetaStepApp`, `zetaStepLeaf`, `zetaStepOne`, `zetaStepTwo`)

Implements and verifies the four per-node transition loops (`zetaStepMod`) for the bottom-up
`zetaDP` dynamic program of `[Dyn2023, Lemma 4.23, App. A.3]`, using the pure specifications and
`zetaDPIso` bridges in `WramZetaDPMath.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical


/-! ## Section 2: Verified Per-Node Transition Loops (`zetaStepMod`) -/

section ZetaStepProcs

private lemma repack_pQOut {tw W : ℕ} (pQOut capOut : ℕ) {qsOut : List (BKState tw W)}
    (hle : qsOut.length ≤ capOut) :
    Assn.list pQOut (encodeBKStateList tw W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords tw W)
        ((capOut - qsOut.length) * bkStateWords tw W) ≤
    Assn.block pQOut (capOut * bkStateWords tw W) := by
  have h1 := Assn.list_le_block (a := pQOut) (encodeBKStateList_length tw W qsOut)
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (pQOut + qsOut.length * bkStateWords tw W)
    ((capOut - qsOut.length) * bkStateWords tw W)))
  rw [← Assn.block_add, ← Nat.add_mul, Nat.add_sub_of_le hle] at h2
  exact h2

/-! ### 2.1 `zetaStepAppBody` & `zetaStepApp`: Appendix node DP table builder -/

/-- Evaluates one appendix representative at `pE` and batch-inserts its BK states into `pTab`. -/
wram_def zetaStepAppBody (evalAppP insBatP : ℕ)
    (tw, W, ell, M, qW, pTab, len0, pE, pAdhX, kX, depU, L, pWOut, pQOut, pCand, pEvalScr,
     pInsScr) {
  d0 := mem[pE]
  kH := mem[pE + 1]
  pV := pE + 2
  pAdjH := pE + 2 + M
  s := kH - kX
  dVal := d0 + depU * s
  dh := dVal / L
  dl := dVal % L
  lenQ := evalAppP(tw, W, ell, pV, kH, pAdjH, M, pAdhX, kX, pWOut, pQOut, pEvalScr)
  len := insBatP(pTab, len0, s, dh, dl, pWOut, pQOut, lenQ, tw, W, ell, qW, pCand, pInsScr)
  return len
}

structure ZetaStepAppBodyIn where
  tw : ℕ
  W : ℕ
  c : ℕ
  ell : ℕ
  X : Finset ℕ
  depU : ℕ
  q_i : ℕ × FinGraph
  es0 : List (ZetaEntry tw W)
  baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepAppBodySpec (ws : ℕ) : Spec ZetaStepAppBodyIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pE : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, M, qW, pTab, d.es0.length, pE, pAdhX, d.X.card, d.depU, d.L,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.X.card ≤ B ∧ M ≤ d.W + 1 ∧
        ClEntryValid d.c d.ell d.X d.q_i ∧
        (∀ q₁ q₂ W', BKCharIso q₁ q₂ → d.baseFn q₁ W' = d.baseFn q₂ W') ∧
        ZetaTableRep d.tw d.W d.X d.es0 d.baseFn ∧
        d.es0.length ≤ d.capTab ∧
        zetaMaxEntries d.tw d.W d.ell ≤ d.capTab ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.q_i.1 + d.depU * (d.q_i.2.verts.card - d.X.card) < 2 ^ ws ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + M * M + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X d.es0) *
      Assn.block (pTab + d.es0.length * Z) ((d.capTab - d.es0.length) * Z) *
      Assn.list pE (encodeClEntry d.c d.ell d.q_i) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pE : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (qsOut : List (BKState d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let qW := bkStateWords d.tw d.W
      let s := d.q_i.2.verts.card - d.X.card
      let esF := zetaInsertBatchModel s (d.q_i.1 + d.depU * s) (d.q_i.2.edges ∩ pairFinset d.X) d.es0 qsOut
      ⌜args = [d.tw, d.W, d.ell, M, qW, pTab, d.es0.length, pE, pAdhX, d.X.card, d.depU, d.L,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = esF.length ∧ esF.length ≤ d.capTab ∧
        (∀ hsub : d.X ⊆ d.q_i.2.verts,
          BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init (mkLeafBG d.q_i.2.verts d.X d.q_i.2.edges hsub)))⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X esF) *
      Assn.block (pTab + esF.length * Z) ((d.capTab - esF.length) * Z) *
      Assn.list pE (encodeClEntry d.c d.ell d.q_i) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaStepAppBody_meets {ws : ℕ} {prog : Program} {f evalAppP insBatP : ℕ}
    {Teval : ℕ → ℕ → ℕ → ℕ} {Tins : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepAppBody evalAppP insBatP))
    (heval : Meets ws prog evalAppP ((zetaEvalAppOneSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hins : Meets ws prog insBatP ((zetaInsertBatchSpec ws).withCost fun d _ =>
      Tins d.tw d.W d.ell d.cap d.qs.length))
    (hins_mono : ∀ tw W ell cap l1 l2, l1 ≤ l2 → Tins tw W ell cap l1 ≤ Tins tw W ell cap l2) :
    Meets ws prog f ((zetaStepAppBodySpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) + 90) := by
  sep_enter d with hXleB hMW hqi_val hbase_inv hrep0 hes0_cap hcapTab hcapOut hdep_ws hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set B := d.ell + 1
  wr_set M := clMaxVerts d.c d.ell
  wr_set qW := bkStateWords d.tw d.W
  have hqi_can : d.q_i.2.IsCanonical := hqi_val.1
  have hqi_sub : d.X ⊆ d.q_i.2.verts := hqi_val.2.1
  have hqi_card : d.q_i.2.verts.card ≤ M := clEntryValid_card_le hXleB hqi_val
  have hX_le_kH : d.X.card ≤ d.q_i.2.verts.card := Finset.card_le_card hqi_sub
  have hqi_W1 : d.q_i.2.verts.card ≤ d.W + 1 := le_trans hqi_card hMW
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpE_end : pE + clEntryWords d.c d.ell ≤ 2 ^ ws := by
    have hlen : (encodeClEntry d.c d.ell d.q_i).length = clEntryWords d.c d.ell := encodeClEntry_length hqi_card
    have := ‹encodeClEntry d.c d.ell d.q_i ≠ [] → pE + (encodeClEntry d.c d.ell d.q_i).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact clEntryWords_pos d.c d.ell))
    rwa [hlen] at this
  have hpE_2M : pE + 2 + M < 2 ^ ws := by
    have hM2_pos : 1 ≤ M * M := Nat.mul_pos (by dsimp only [M, clMaxVerts]; wr_omega) (by dsimp only [M, clMaxVerts]; wr_omega)
    have hE_def : clEntryWords d.c d.ell = 2 + M + M * M := rfl
    wr_omega
  have hws_eval : d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W +
      M * M + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by dsimp only [B, M, qW] at hws ⊢; wr_omega
  sep_apply (assn_encodeClEntry_split pE hqi_card)
  sep_step -- d0 := mem[pE]
  sep_step -- kH := mem[pE + 1]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hd0 hkH
  subst d0; subst kH
  sep_step -- pV := pE + 2
  sep_step -- pAdjH := pE + 2 + M
  try subst pAdjH
  sep_step -- s := kH - kX
  try subst s
  sep_step -- dVal := d0 + depU * s
  try subst dVal
  sep_step -- dh := dVal / L
  try subst dh
  sep_step -- dl := dVal % L
  try subst dl
  sep_step from (⟨d.tw, d.W, d.ell, M, d.q_i.2, d.X, d.capOut⟩ : ZetaEvalAppOneIn)
  sep_apply (assn_encodeClEntry_split pE hqi_card).symm
  have hqsOut_rep : BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init
      (mkLeafBG d.q_i.2.verts d.X d.q_i.2.edges hqi_sub)) :=
    ‹∀ hsub : d.X ⊆ d.q_i.2.verts, BKStateSetRep qsOut _› hqi_sub
  have hqsOut_le : qsOut.length ≤ bkMaxStates d.tw d.W := bkStateSetRep_length_le hqsOut_rep
  have hqsOut_cap : qsOut.length ≤ d.capOut := le_trans hqsOut_le hcapOut
  have hW_sub : d.q_i.2.edges ∩ pairFinset d.X ⊆ pairFinset d.X := Finset.inter_subset_right
  have hes_sub : ∀ e ∈ d.es0, e.2.2.1 ⊆ pairFinset d.X := fun e he => (hrep0.2.1 e he).1
  have hcaps : ∀ j ≤ qsOut.length,
      (zetaInsertBatchModel (d.q_i.2.verts.card - d.X.card)
        (d.q_i.1 + d.depU * (d.q_i.2.verts.card - d.X.card))
        (d.q_i.2.edges ∩ pairFinset d.X) d.es0 (qsOut.take j)).length ≤ d.capTab := fun j _ =>
    le_trans (zetaInsertBatchModel_length_le_cap hXleB hbase_inv hrep0 hW_sub qsOut j) hcapTab
  have hws_ins : d.capTab * zetaEntryWords d.tw d.W d.ell + qsOut.length * bkStateWords d.tw d.W +
      zetaEntryWords d.tw d.W d.ell + zetaInsScrWords d.tw d.W + 128 < 2 ^ ws := by
    have : qsOut.length * qW ≤ d.capOut * qW := Nat.mul_le_mul_right qW hqsOut_cap
    dsimp only [Z, qW] at hws this; wr_omega
  sep_step from (⟨d.tw, d.W, d.ell, d.X, d.capTab, d.es0,
    d.q_i.2.verts.card - d.X.card, d.q_i.1 + d.depU * (d.q_i.2.verts.card - d.X.card),
    d.q_i.2.edges ∩ pairFinset d.X, qsOut, d.L⟩ : ZetaInsertBatchIn)
  sep_apply (Assn.list_le_block (a := pWOut) (encodeClAdj_length B ⟨d.X, d.q_i.2.edges ∩ pairFinset d.X⟩))
  sep_apply (repack_pQOut pQOut d.capOut hqsOut_cap)
  have hcap_fin : (zetaInsertBatchModel (d.q_i.2.verts.card - d.X.card)
      (d.q_i.1 + d.depU * (d.q_i.2.verts.card - d.X.card))
      (d.q_i.2.edges ∩ pairFinset d.X) d.es0 qsOut).length ≤ d.capTab := by
    simpa [List.take_length] using hcaps qsOut.length le_rfl
  have hTins_le : Tins d.tw d.W d.ell d.capTab qsOut.length ≤
      Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) :=
    hins_mono d.tw d.W d.ell d.capTab _ _ hqsOut_le
  sep_step -- return len

/-- Populates the flat `zetaDP` table `pTab` at an appendix node `u` by looping over all closure
representatives in `pClRow` (`[len] ++ encodeClState c ell qs`), calling `bodyP`. -/
wram_def zetaStepApp (bodyP : ℕ)
    (tw, W, c, ell, E, qW, pTab, pClRow, pAdhX, kX, depU, L, pWOut, pQOut, pCand, pEvalScr,
     pInsScr) {
  M := c + ell + 1
  lenCl := mem[pClRow]
  len := 0
  i := 0
  while i < lenCl {
    pE := pClRow + 1 + i * E
    len := bodyP(tw, W, ell, M, qW, pTab, len, pE, pAdhX, kX, depU, L, pWOut, pQOut, pCand,
      pEvalScr, pInsScr)
    i := i + 1
  }
  return len
}

structure ZetaStepAppIn where
  tw : ℕ
  W : ℕ
  c : ℕ
  ell : ℕ
  X : Finset ℕ
  depU : ℕ
  R : ClosureState
  clRow : List ℕ
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepAppSpec (ws : ℕ) : Spec ZetaStepAppIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pClRow : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let E := clEntryWords d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.c, d.ell, E, qW, pTab, pClRow, pAdhX, d.X.card, d.depU, d.L,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.X.card ≤ B ∧ M ≤ d.W + 1 ∧
        clStateRowRep d.c d.ell d.X d.R d.clRow ∧
        zetaMaxEntries d.tw d.W d.ell ≤ d.capTab ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        (∀ p ∈ d.R, p.1 + d.depU * (p.2.verts.card - d.X.card) < 2 ^ ws) ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + M * M + B * B + clStateRowWords d.c d.ell + 256 < 2 ^ ws⌝ *
      Assn.block pTab (d.capTab * Z) *
      Assn.list pClRow d.clRow *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pClRow : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (es : List (ZetaEntry d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let E := clEntryWords d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.c, d.ell, E, qW, pTab, pClRow, pAdhX, d.X.card, d.depU, d.L,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = es.length ∧ es.length ≤ d.capTab ∧
        ∃ qs : List (ℕ × FinGraph),
          ClStateRep d.c d.ell d.X qs d.R ∧
          ZetaTableRep d.tw d.W d.X es (zetaStepAppFn d.tw d.W d.depU d.X qs qs.length)⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X es) *
      Assn.block (pTab + es.length * Z) ((d.capTab - es.length) * Z) *
      Assn.list pClRow d.clRow *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def ZetaStepAppInv {tw W : ℕ} (depU capTab : ℕ) (X : Finset ℕ)
    (qs : List (ℕ × FinGraph)) (i : ℕ) (es : List (ZetaEntry tw W)) : Prop :=
  i ≤ qs.length ∧ es.length ≤ capTab ∧
  ZetaTableRep tw W X es (zetaStepAppFn tw W depU X qs i)

theorem zetaStepApp_meets {ws : ℕ} {prog : Program} {f bodyP : ℕ}
    {Tbody : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepApp bodyP))
    (hbody : Meets ws prog bodyP ((zetaStepAppBodySpec ws).withCost fun d _ =>
      Tbody d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaStepAppSpec ws).withCost fun d _ =>
      clMaxStates d.c d.ell * (Tbody d.tw d.W d.ell d.capTab + 60) + 60) := by
  sep_enter d with hXleB hMW hclRow hcapTab hcapOut hdep_ws hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set B := d.ell + 1
  wr_set M := clMaxVerts d.c d.ell
  wr_set E := clEntryWords d.c d.ell
  wr_set qW := bkStateWords d.tw d.W
  obtain ⟨qs, hqs_rep, hqs_len, henc_len, hcl_split⟩ := assn_clStateRow_split hXleB pClRow hclRow
  sep_apply hcl_split
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hM_def : d.c + d.ell + 1 = M := rfl
  have hM_ws : d.c + d.ell + 1 < 2 ^ ws := by
    have : M ≤ M * M := Nat.le_mul_self M
    dsimp only [M, clMaxVerts] at this hws ⊢; wr_omega
  have hE_pos : 1 ≤ E := clEntryWords_pos d.c d.ell
  have hpCl_end : pClRow + 1 + qs.length * E ≤ 2 ^ ws := by
    by_cases hq0 : qs.length = 0
    · have := ‹([qs.length] : List ℕ) ≠ [] → pClRow + ([qs.length] : List ℕ).length ≤ 2 ^ ws› (by simp)
      simp only [List.length_singleton, hq0, Nat.zero_mul, Nat.add_zero] at this ⊢; exact this
    · have := ‹encodeClState d.c d.ell qs ≠ [] → pClRow + 1 + (encodeClState d.c d.ell qs).length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by rw [henc_len]; exact Nat.mul_pos (by wr_omega) hE_pos))
      rwa [henc_len] at this
  have hws_body : d.capTab * zetaEntryWords d.tw d.W d.ell + d.capOut * bkStateWords d.tw d.W +
      zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
      clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + (d.ell + 1) * (d.ell + 1) + 256 < 2 ^ ws := by
    dsimp only [Z, B, M, qW] at hws; wr_omega
  generalize hsc : Tbody d.tw d.W d.ell d.capTab + 60 = stepC
  have hcost_qs : qs.length * stepC ≤ clMaxStates d.c d.ell * stepC :=
    Nat.mul_le_mul_right stepC hqs_len
  have hcost_qs_z : ((qs.length : ℤ) - (0 : ℕ)) * (stepC : ℤ) ≤ ↑(clMaxStates d.c d.ell * stepC + 60) - 34 := by
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hle : (qs.length : ℤ) * (stepC : ℤ) ≤ (clMaxStates d.c d.ell : ℤ) * (stepC : ℤ) := by
      exact_mod_cast hcost_qs
    wr_linarith
  sep_step -- M := c + ell + 1
  rw [hM_def] at hM_1; subst M_1
  sep_step -- lenCl := mem[pClRow]
  dsimp only [List.getElem_cons_zero] at hlenCl; subst lenCl
  sep_step -- len := 0
  sep_step -- i := 0
  sep_apply (show Assn.block pTab (d.capTab * Z) =
    Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X []) *
    Assn.block (pTab + ([] : List (ZetaEntry d.tw d.W)).length * Z)
      ((d.capTab - ([] : List (ZetaEntry d.tw d.W)).length) * Z) from by
    simp [encodeZetaTable])
  sep_while (fun st : ℕ × List (ZetaEntry d.tw d.W) × ℕ =>
    (⟨[d.tw, d.W, d.c, d.ell, E, qW, pTab, pClRow, pAdhX, d.X.card, d.depU, d.L,
        pWOut, pQOut, pCand, pEvalScr, pInsScr, M, qs.length, st.2.1.length, st.1, st.2.2],
      ZetaStepAppInv d.depU d.capTab d.X qs st.1 st.2.1,
      (qs.length - st.1) * stepC + 16,
      [Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X st.2.1),
       Assn.block (pTab + st.2.1.length * Z) ((d.capTab - st.2.1.length) * Z),
       Assn.list pClRow [qs.length],
       Assn.list (pClRow + 1) (encodeClState d.c d.ell qs),
       Assn.list (pClRow + 1 + qs.length * E) ((d.clRow.drop 1).drop (qs.length * E)),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.block pWOut (B * B),
       Assn.block pQOut (d.capOut * qW),
       Assn.block pCand Z,
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => qs.length - st.1)
    from (0, [], 0)
    with ⟨i, es, pE0⟩
  · rw [ZetaStepAppInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_i⟩
    have hi_lt : i < qs.length := by wr_omega
    wr_set q_i := qs[i]'hi_lt
    have hqi_mem : q_i ∈ qs := List.getElem_mem hi_lt
    have hqi_val : ClEntryValid d.c d.ell d.X q_i := hqs_rep.2.2 q_i hqi_mem
    have hdep_qi : q_i.1 + d.depU * (q_i.2.verts.card - d.X.card) < 2 ^ ws :=
      hdep_ws q_i ((hqs_rep.2.1 q_i).mp hqi_mem)
    have hiE_le : (i + 1) * E ≤ qs.length * E := Nat.mul_le_mul_right E hi_lt
    have hpE_lt : pClRow + 1 + i * E < 2 ^ ws := by
      have : i * E + E = (i + 1) * E := by ring
      wr_omega
    sep_step -- pE := pClRow + 1 + i * E
    subst pE
    sep_apply (assn_encodeClState_split_at (pClRow + 1) hXleB hqs_rep.2.2 hi_lt)
    have hbase_inv := zetaStepAppFn_iso_inv d.tw d.W d.depU d.X qs i
    sep_step from (⟨d.tw, d.W, d.c, d.ell, d.X, d.depU, q_i, es,
      zetaStepAppFn d.tw d.W d.depU d.X qs i, d.capTab, d.capOut, d.L⟩ : ZetaStepAppBodyIn)
    sep_apply (assn_encodeClState_split_at (pClRow + 1) hXleB hqs_rep.2.2 hi_lt).symm
    have hqsOut_rep := ‹∀ hsub : d.X ⊆ q_i.2.verts, BKStateSetRep qsOut _› hqi_val.2.1
    wr_set es' := zetaInsertBatchModel (q_i.2.verts.card - d.X.card)
      (q_i.1 + d.depU * (q_i.2.verts.card - d.X.card)) (q_i.2.edges ∩ pairFinset d.X) es qsOut
    have hrep_next : ZetaTableRep d.tw d.W d.X es' (zetaStepAppFn d.tw d.W d.depU d.X qs (i + 1)) := by
      rw [← zetaStepAppFn_succ hi_lt hqi_val.2.1 hqsOut_rep]
      exact zetaInsertBatchModel_rep hbase_inv hrep_i Finset.inter_subset_right qsOut
    have hinv' : ZetaStepAppInv d.depU d.capTab d.X qs (i + 1) es' := by
      rw [ZetaStepAppInv_def]; exact ⟨by wr_omega, ‹es'.length ≤ d.capTab›, hrep_next⟩
    have hstep_split : ((qs.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((qs.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- i := i + 1
  · rw [ZetaStepAppInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_end⟩
    have hi_eq : i = qs.length := by wr_omega
    subst hi_eq
    sep_apply hcl_split.symm
    have hpost_ex : ∃ qs' : List (ℕ × FinGraph),
        ClStateRep d.c d.ell d.X qs' d.R ∧
        ZetaTableRep d.tw d.W d.X es (zetaStepAppFn d.tw d.W d.depU d.X qs' qs'.length) :=
      ⟨qs, hqs_rep, hrep_end⟩
    sep_step -- return len
  · rw [ZetaStepAppInv_def]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [zetaStepAppFn_zero]; exact zetaTableRep_empty d.tw d.W d.X

/-! ### 2.2 `zetaStepLeaf`: Prefix leaf DP table builder -/

/-- Populates `pTab` at a prefix leaf node `(pBag, kB, pEdges, pAdhX, kX)` via `evalLeafP` + `insBatP`. -/
wram_def zetaStepLeaf (evalLeafP insBatP : ℕ)
    (tw, W, ell, qW, pTab, pBag, kB, pEdges, pAdhX, kX, pWOut, pQOut, pCand, pEvalScr, pInsScr) {
  lenQ := evalLeafP(tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pWOut, pQOut, pEvalScr)
  len := insBatP(pTab, 0, 0, 0, 0, pWOut, pQOut, lenQ, tw, W, ell, qW, pCand, pInsScr)
  return len
}

structure ZetaStepLeafIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepLeafSpec (ws : ℕ) : Spec ZetaStepLeafIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qW, pTab, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        zetaMaxEntries d.tw d.W d.ell ≤ d.capTab ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.block pTab (d.capTab * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (es : List (ZetaEntry d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qW, pTab, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = es.length ∧ es.length ≤ d.capTab ∧
        ∀ hX : d.X ⊆ d.HB.verts,
          ZetaTableRep d.tw d.W d.X es (zetaStepLeafFn d.tw d.W d.HB d.X hX)⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X es) *
      Assn.block (pTab + es.length * Z) ((d.capTab - es.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaStepLeaf_meets {ws : ℕ} {prog : Program} {f evalLeafP insBatP : ℕ}
    {Teval : ℕ → ℕ → ℕ → ℕ} {Tins : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepLeaf evalLeafP insBatP))
    (heval : Meets ws prog evalLeafP ((zetaEvalLeafSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hins : Meets ws prog insBatP ((zetaInsertBatchSpec ws).withCost fun d _ =>
      Tins d.tw d.W d.ell d.cap d.qs.length))
    (hins_mono : ∀ tw W ell cap l1 l2, l1 ≤ l2 → Tins tw W ell cap l1 ≤ Tins tw W ell cap l2) :
    Meets ws prog f ((zetaStepLeafSpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) + 80) := by
  sep_enter d with hcan hXB hBB hBW hcapTab hcapOut hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set B := d.ell + 1
  wr_set qW := bkStateWords d.tw d.W
  have hXleB : d.X.card ≤ B := le_trans (Finset.card_le_card hXB) hBB
  sep_words
  have hws_eval : d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W +
      (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
    dsimp only [B, qW] at hws; wr_omega
  sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.capOut⟩ : ZetaEvalLeafIn)
  have hqsOut_rep : BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init
      (mkLeafBG d.HB.verts d.X d.HB.edges hXB)) :=
    ‹∀ hsub : d.X ⊆ d.HB.verts, BKStateSetRep qsOut _› hXB
  have hqsOut_le : qsOut.length ≤ bkMaxStates d.tw d.W := bkStateSetRep_length_le hqsOut_rep
  have hqsOut_cap : qsOut.length ≤ d.capOut := le_trans hqsOut_le hcapOut
  sep_apply (show Assn.block pTab (d.capTab * Z) =
    Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X []) *
    Assn.block (pTab + ([] : List (ZetaEntry d.tw d.W)).length * Z)
      ((d.capTab - ([] : List (ZetaEntry d.tw d.W)).length) * Z) from by
    simp [encodeZetaTable])
  have hcaps : ∀ j ≤ qsOut.length,
      (zetaInsertBatchModel 0 0 ∅ ([] : List (ZetaEntry d.tw d.W)) (qsOut.take j)).length ≤ d.capTab := fun j _ =>
    le_trans (zetaInsertBatchModel_length_le_cap hXleB (fun _ _ _ _ => rfl)
      (zetaTableRep_empty d.tw d.W d.X) (Finset.empty_subset _) qsOut j) hcapTab
  have hnil_sub : ∀ e ∈ ([] : List (ZetaEntry d.tw d.W)), e.2.2.1 ⊆ pairFinset d.X := fun _ h => by cases h
  have hempty_sub : (∅ : Finset (Sym2 ℕ)) ⊆ pairFinset d.X := Finset.empty_subset _
  have hws_ins : d.capTab * zetaEntryWords d.tw d.W d.ell + qsOut.length * bkStateWords d.tw d.W +
      zetaEntryWords d.tw d.W d.ell + zetaInsScrWords d.tw d.W + 128 < 2 ^ ws := by
    have : qsOut.length * qW ≤ d.capOut * qW := Nat.mul_le_mul_right qW hqsOut_cap
    dsimp only [Z, qW] at hws this; wr_omega
  sep_step from (⟨d.tw, d.W, d.ell, d.X, d.capTab, [], 0, 0, ∅, qsOut, d.L⟩ : ZetaInsertBatchIn)
  sep_apply (Assn.list_le_block (a := pWOut) (encodeClAdj_length B ⟨d.X, ∅⟩))
  sep_apply (repack_pQOut pQOut d.capOut hqsOut_cap)
  wr_set es' := zetaInsertBatchModel 0 0 ∅ ([] : List (ZetaEntry d.tw d.W)) qsOut
  have hrep_out : ∀ hX : d.X ⊆ d.HB.verts,
      ZetaTableRep d.tw d.W d.X es' (zetaStepLeafFn d.tw d.W d.HB d.X hX) := fun hX => by
    rw [← zetaStepLeafFn_eq_batch hX hqsOut_rep]
    exact zetaInsertBatchModel_rep (fun _ _ _ _ => rfl) (zetaTableRep_empty d.tw d.W d.X)
      (Finset.empty_subset _) qsOut
  have hes'_cap : es'.length ≤ d.capTab := le_trans (zetaTableRep_length_le hXleB (hrep_out hXB)) hcapTab
  have hTins_le : Tins d.tw d.W d.ell d.capTab qsOut.length ≤
      Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) :=
    hins_mono d.tw d.W d.ell d.capTab _ _ hqsOut_le
  sep_step -- return len

/-! ### 2.3 `zetaStepOneBody` & `zetaStepOne`: 1-child prefix node DP table builder -/

/-- Evaluates one child DP entry at `pEy` and batch-inserts its BK states into `pTab`. -/
wram_def zetaStepOneBody (evalOneP insBatP : ℕ)
    (tw, W, ell, qOff, qW, pTab, len0, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pEy,
     pWOut, pQOut, pCand, pEvalScr, pInsScr) {
  sy := mem[pEy]
  hy := mem[pEy + 1]
  ly := mem[pEy + 2]
  pWy := pEy + 3
  pQy := pEy + qOff
  lenQ := evalOneP(tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pWy, pQy, pWOut, pQOut, pEvalScr)
  len := insBatP(pTab, len0, sy, hy, ly, pWOut, pQOut, lenQ, tw, W, ell, qW, pCand, pInsScr)
  return len
}

structure ZetaStepOneBodyIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  ey : ZetaEntry tw W
  es0 : List (ZetaEntry tw W)
  baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepOneBodySpec (ws : ℕ) : Spec ZetaStepOneBodyIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pEy : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qOff, qW, pTab, d.es0.length, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pEy,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.ey.2.2.1 ⊆ pairFinset d.Y ∧
        (∀ q₁ q₂ W', BKCharIso q₁ q₂ → d.baseFn q₁ W' = d.baseFn q₂ W') ∧
        ZetaTableRep d.tw d.W d.X d.es0 d.baseFn ∧
        d.es0.length ≤ d.capTab ∧
        zetaMaxEntries d.tw d.W d.ell ≤ d.capTab ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X d.es0) *
      Assn.block (pTab + d.es0.length * Z) ((d.capTab - d.es0.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pEy : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (qsOut : List (BKState d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      let esF := zetaInsertBatchModel d.ey.1 d.ey.2.1 (d.ey.2.2.1 ∩ pairFinset d.X) d.es0 qsOut
      ⌜args = [d.tw, d.W, d.ell, qOff, qW, pTab, d.es0.length, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pEy,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = esF.length ∧ esF.length ≤ d.capTab ∧
        BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).trans
          d.HB.verts d.X d.Y ∅ (d.HB.edges ∪ (d.ey.2.2.1 \ pairFinset d.X)) {d.ey.2.2.2} none)⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X esF) *
      Assn.block (pTab + esF.length * Z) ((d.capTab - esF.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaStepOneBody_meets {ws : ℕ} {prog : Program} {f evalOneP insBatP : ℕ}
    {Teval : ℕ → ℕ → ℕ → ℕ} {Tins : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepOneBody evalOneP insBatP))
    (heval : Meets ws prog evalOneP ((zetaEvalOneCandSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hins : Meets ws prog insBatP ((zetaInsertBatchSpec ws).withCost fun d _ =>
      Tins d.tw d.W d.ell d.cap d.qs.length))
    (hins_mono : ∀ tw W ell cap l1 l2, l1 ≤ l2 → Tins tw W ell cap l1 ≤ Tins tw W ell cap l2) :
    Meets ws prog f ((zetaStepOneBodySpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) + 90) := by
  sep_enter d with hcan hXB hYB hBB hBW heyW hbase_inv hrep0 hes0_cap hcapTab hcapOut hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set B := d.ell + 1
  wr_set qOff := 3 + B * B
  wr_set qW := bkStateWords d.tw d.W
  have hXleB : d.X.card ≤ B := le_trans (Finset.card_le_card hXB) hBB
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hqW_pos : 1 ≤ qW := by dsimp only [qW, bkStateWords]; wr_omega
  have hZ_eq : Z = qOff + qW := rfl
  have h2_le_qOff : 3 ≤ qOff := by dsimp only [qOff]; wr_omega
  have hpEy_end : pEy + Z ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey).length = Z := encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey ≠ [] →
        pEy + (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; wr_omega))
    rwa [hlen] at this
  have hws_eval : d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W +
      (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by dsimp only [B, qW] at hws; wr_omega
  sep_apply (assn_encodeZetaEntry_split pEy)
  sep_step -- sy := mem[pEy]
  sep_step -- hy := mem[pEy + 1]
  sep_step -- ly := mem[pEy + 2]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsy hhy hly
  subst sy; subst hy; subst ly
  sep_step -- pWy := pEy + 3
  sep_step -- pQy := pEy + qOff
  sep_apply (show Assn.list (pEy + 3 + (d.ell + 1) * (d.ell + 1))
      (encodeBKState d.tw d.W d.ey.2.2.2) =
    Assn.list (pEy + qOff) (encodeBKState d.tw d.W d.ey.2.2.2) from
    congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ey.2.2.2)) (by dsimp only [qOff, B]; wr_omega))
  sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.ey.2.2.1, d.ey.2.2.2, d.capOut⟩ : ZetaEvalOneCandIn)
  sep_apply (show Assn.list (pEy + qOff) (encodeBKState d.tw d.W d.ey.2.2.2) =
    Assn.list (pEy + 3 + (d.ell + 1) * (d.ell + 1)) (encodeBKState d.tw d.W d.ey.2.2.2) from
    congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ey.2.2.2)) (by dsimp only [qOff, B]; wr_omega))
  sep_apply (assn_encodeZetaEntry_split pEy).symm
  have hqsOut_le : qsOut.length ≤ bkMaxStates d.tw d.W := bkStateSetRep_length_le ‹BKStateSetRep qsOut _›
  have hqsOut_cap : qsOut.length ≤ d.capOut := le_trans hqsOut_le hcapOut
  have hW_sub : d.ey.2.2.1 ∩ pairFinset d.X ⊆ pairFinset d.X := Finset.inter_subset_right
  have hes_sub : ∀ e ∈ d.es0, e.2.2.1 ⊆ pairFinset d.X := fun e he => (hrep0.2.1 e he).1
  have hcaps : ∀ j ≤ qsOut.length,
      (zetaInsertBatchModel d.ey.1 d.ey.2.1 (d.ey.2.2.1 ∩ pairFinset d.X) d.es0 (qsOut.take j)).length ≤ d.capTab := fun j _ =>
    le_trans (zetaInsertBatchModel_length_le_cap hXleB hbase_inv hrep0 hW_sub qsOut j) hcapTab
  have hws_ins : d.capTab * zetaEntryWords d.tw d.W d.ell + qsOut.length * bkStateWords d.tw d.W +
      zetaEntryWords d.tw d.W d.ell + zetaInsScrWords d.tw d.W + 128 < 2 ^ ws := by
    have : qsOut.length * qW ≤ d.capOut * qW := Nat.mul_le_mul_right qW hqsOut_cap
    dsimp only [Z, qW] at hws this; wr_omega
  sep_step from (⟨d.tw, d.W, d.ell, d.X, d.capTab, d.es0,
    d.ey.1, d.ey.2.1, d.ey.2.2.1 ∩ pairFinset d.X, qsOut, d.L⟩ : ZetaInsertBatchIn)
  sep_apply (Assn.list_le_block (a := pWOut) (encodeClAdj_length B ⟨d.X, d.ey.2.2.1 ∩ pairFinset d.X⟩))
  sep_apply (repack_pQOut pQOut d.capOut hqsOut_cap)
  have hcap_fin : (zetaInsertBatchModel d.ey.1 d.ey.2.1 (d.ey.2.2.1 ∩ pairFinset d.X) d.es0 qsOut).length ≤ d.capTab := by
    simpa [List.take_length] using hcaps qsOut.length le_rfl
  have hTins_le : Tins d.tw d.W d.ell d.capTab qsOut.length ≤
      Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) :=
    hins_mono d.tw d.W d.ell d.capTab _ _ hqsOut_le
  sep_step -- return len

/-- Populates `pTab` at a 1-child prefix node by looping over child table `pTabY[0..lenY)`. -/
wram_def zetaStepOne (bodyP : ℕ)
    (tw, W, ell, Z, qOff, qW, pTab, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pTabY, lenY,
     pWOut, pQOut, pCand, pEvalScr, pInsScr) {
  len := 0
  iy := 0
  while iy < lenY {
    pEy := pTabY + iy * Z
    len := bodyP(tw, W, ell, qOff, qW, pTab, len, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pEy,
      pWOut, pQOut, pCand, pEvalScr, pInsScr)
    iy := iy + 1
  }
  return len
}

structure ZetaStepOneIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  esY : List (ZetaEntry tw W)
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepOneSpec (ws : ℕ) : Spec ZetaStepOneIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pTabY : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, pTab, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pTabY, d.esY.length,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset d.Y) ∧
        d.esY.length ≤ zetaMaxEntries d.tw d.W d.ell ∧
        zetaMaxEntries d.tw d.W d.ell ≤ d.capTab ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.block pTab (d.capTab * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pTabY : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (es : List (ZetaEntry d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, pTab, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pTabY, d.esY.length,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = es.length ∧ es.length ≤ d.capTab ∧
        ZetaTableRep d.tw d.W d.X es (zetaStepOneFn d.tw d.W d.HB d.X d.Y d.esY d.esY.length)⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X es) *
      Assn.block (pTab + es.length * Z) ((d.capTab - es.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def ZetaStepOneInv {tw W : ℕ} (HB : FinGraph) (X Y : Finset ℕ) (capTab : ℕ)
    (esY : List (ZetaEntry tw W)) (iy : ℕ) (es : List (ZetaEntry tw W)) : Prop :=
  iy ≤ esY.length ∧ es.length ≤ capTab ∧
  ZetaTableRep tw W X es (zetaStepOneFn tw W HB X Y esY iy)

theorem zetaStepOne_meets {ws : ℕ} {prog : Program} {f bodyP : ℕ}
    {Tbody : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepOne bodyP))
    (hbody : Meets ws prog bodyP ((zetaStepOneBodySpec ws).withCost fun d _ =>
      Tbody d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaStepOneSpec ws).withCost fun d _ =>
      d.esY.length * (Tbody d.tw d.W d.ell d.capTab + 60) + 60) := by
  sep_enter d with hcan hXB hYB hBB hBW hesY_W hesY_max hcapTab hcapOut hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set B := d.ell + 1
  wr_set qOff := 3 + B * B
  wr_set qW := bkStateWords d.tw d.W
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_pos : 2 ≤ Z := by dsimp only [Z, zetaEntryWords]; wr_omega
  have hpTabY_end : 0 < d.esY.length → pTabY + d.esY.length * Z ≤ 2 ^ ws := fun h => by
    have hlen : (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY).length = d.esY.length * Z :=
        encodeZetaTable_length
    have := ‹encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY ≠ [] →
        pTabY + (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h (by wr_omega)))
    rwa [hlen] at this
  have hws_body : d.capTab * zetaEntryWords d.tw d.W d.ell + d.capOut * bkStateWords d.tw d.W +
      zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
      (d.ell + 1) * (d.ell + 1) + 256 < 2 ^ ws := by dsimp only [Z, B, qW] at hws; exact hws
  generalize hsc : Tbody d.tw d.W d.ell d.capTab + 60 = stepC
  sep_step -- len := 0
  sep_step -- iy := 0
  sep_apply (show Assn.block pTab (d.capTab * Z) =
    Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X []) *
    Assn.block (pTab + ([] : List (ZetaEntry d.tw d.W)).length * Z)
      ((d.capTab - ([] : List (ZetaEntry d.tw d.W)).length) * Z) from by
    simp [encodeZetaTable])
  sep_while (fun st : ℕ × List (ZetaEntry d.tw d.W) × ℕ =>
    (⟨[d.tw, d.W, d.ell, Z, qOff, qW, pTab, pBag, d.HB.verts.card, pEdges,
        pAdhX, d.X.card, pAdhY, d.Y.card, pTabY, d.esY.length,
        pWOut, pQOut, pCand, pEvalScr, pInsScr,
        st.2.1.length, st.1, st.2.2],
      ZetaStepOneInv d.HB d.X d.Y d.capTab d.esY st.1 st.2.1,
      (d.esY.length - st.1) * stepC + 16,
      [Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X st.2.1),
       Assn.block (pTab + st.2.1.length * Z) ((d.capTab - st.2.1.length) * Z),
       Assn.list pBag (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdges (encodeClAdj B d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdhY (d.Y.sort (· ≤ ·)),
       Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY),
       Assn.block pWOut (B * B),
       Assn.block pQOut (d.capOut * qW),
       Assn.block pCand Z,
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.esY.length - st.1)
    from (0, [], 0)
    with ⟨iy, es, pEy0⟩
  · rw [ZetaStepOneInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_i⟩
    have hi_lt : iy < d.esY.length := by wr_omega
    wr_set ey := d.esY[iy]'hi_lt
    have hey_W : ey.2.2.1 ⊆ pairFinset d.Y := hesY_W ey (List.getElem_mem hi_lt)
    have hiyZ_le : (iy + 1) * Z ≤ d.esY.length * Z := Nat.mul_le_mul_right Z hi_lt
    have hpEy_lt : pTabY + iy * Z < 2 ^ ws := by
      have := hpTabY_end (by wr_omega)
      have : iy * Z + Z = (iy + 1) * Z := by ring
      wr_omega
    sep_step -- pEy := pTabY + iy * Z
    subst pEy
    sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt)
    have hbase_inv := zetaStepOneFn_iso_inv d.tw d.W d.HB d.X d.Y d.esY iy
    sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, ey, es,
      zetaStepOneFn d.tw d.W d.HB d.X d.Y d.esY iy, d.capTab, d.capOut, d.L⟩ : ZetaStepOneBodyIn)
    sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt).symm
    wr_set es' := zetaInsertBatchModel ey.1 ey.2.1 (ey.2.2.1 ∩ pairFinset d.X) es qsOut
    have hrep_next : ZetaTableRep d.tw d.W d.X es' (zetaStepOneFn d.tw d.W d.HB d.X d.Y d.esY (iy + 1)) := by
      rw [← zetaStepOneFn_succ hi_lt ‹BKStateSetRep qsOut _›]
      exact zetaInsertBatchModel_rep hbase_inv hrep_i Finset.inter_subset_right qsOut
    have hinv' : ZetaStepOneInv d.HB d.X d.Y d.capTab d.esY (iy + 1) es' := by
      rw [ZetaStepOneInv_def]; exact ⟨by wr_omega, ‹es'.length ≤ d.capTab›, hrep_next⟩
    have hstep_split : ((d.esY.length : ℤ) - (iy : ℤ)) * (stepC : ℤ) =
        ((d.esY.length : ℤ) - ((iy + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- iy := iy + 1
  · rw [ZetaStepOneInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_end⟩
    have hi_eq : iy = d.esY.length := by wr_omega
    subst hi_eq
    sep_step -- return len
  · rw [ZetaStepOneInv_def]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [zetaStepOneFn_zero]; exact zetaTableRep_empty d.tw d.W d.X

end ZetaStepProcs

end MinorDecomp.Dyn
