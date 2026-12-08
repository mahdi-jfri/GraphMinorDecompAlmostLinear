module

public import MinorDecomp.Dyn.WramZetaDP0

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Binary-Node `zetaDP` Transition Loop (`zetaStepTwo`) and `zetaStepMod`

Implements and verifies `zetaStepTwoInnerBody`, `zetaStepTwoInner`, `zetaStepTwo`, and the
composed deterministic module `zetaStepMod` (`[Dyn2023, Lemma 4.23, App. A.3]`), importing
`zetaStepApp`, `zetaStepLeaf`, and `zetaStepOne` from `WramZetaDP0.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ZetaStepProcs

private lemma repack_pQOut2 {tw W : ℕ} (pQOut capOut : ℕ) {qsOut : List (BKState tw W)}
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

/-! ### 2.4 `zetaStepTwoInnerBody`, `zetaStepTwoInner`, & `zetaStepTwo` -/

/-- Evaluates one `(ey, ez)` pair (with `ez` at `pEz`) and batch-inserts its BK states into `pTab`. -/
wram_def zetaStepTwoInnerBody (evalTwoP insBatP : ℕ)
    (tw, W, ell, qOff, qW, L, pTab, len0, pBag, kB, pEdges,
     pAdhX, kX, pAdhY, kY, pAdhZ, kZ, sy, hy, ly, pWy, pQy, pEz,
     pWOut, pQOut, pCand, pEvalScr, pInsScr) {
  sz := mem[pEz]
  hz := mem[pEz + 1]
  lz := mem[pEz + 2]
  pWz := pEz + 3
  pQz := pEz + qOff
  sTot := sy + sz
  lSum := ly + lz
  hTot := hy + hz + lSum / L
  lTot := lSum % L
  lenQ := evalTwoP(tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
    pWy, pQy, pWz, pQz, pWOut, pQOut, pEvalScr)
  len := insBatP(pTab, len0, sTot, hTot, lTot, pWOut, pQOut, lenQ, tw, W, ell, qW, pCand, pInsScr)
  return len
}

structure ZetaStepTwoInnerBodyIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  ey : ZetaEntry tw W
  ez : ZetaEntry tw W
  es0 : List (ZetaEntry tw W)
  baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepTwoInnerBodySpec (ws : ℕ) : Spec ZetaStepTwoInnerBodyIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pQy : ℕ) (pEz : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qOff, qW, d.L, pTab, d.es0.length, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L, pWy, pQy, pEz,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.ey.2.2.1 ⊆ pairFinset d.Y ∧ d.ez.2.2.1 ⊆ pairFinset d.Z ∧
        d.ey.1 + d.ez.1 < 2 ^ ws ∧ (d.ey.2.1 + d.ez.2.1) / d.L < 2 ^ ws ∧
        d.ey.2.1 % d.L + d.ez.2.1 % d.L < 2 ^ ws ∧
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
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.ey.2.2.1⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.ey.2.2.2) *
      Assn.list pEz (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pQy : ℕ) (pEz : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (qsOut : List (BKState d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      let esF := zetaInsertBatchModel (d.ey.1 + d.ez.1) (d.ey.2.1 + d.ez.2.1)
        ((d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X) d.es0 qsOut
      ⌜args = [d.tw, d.W, d.ell, qOff, qW, d.L, pTab, d.es0.length, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L, pWy, pQy, pEz,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = esF.length ∧ esF.length ≤ d.capTab ∧
        BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).trans d.HB.verts d.X d.Y d.Z
          (d.HB.edges ∪ ((d.ey.2.2.1 ∪ d.ez.2.2.1) \ pairFinset d.X))
          {d.ey.2.2.2} (some {d.ez.2.2.2}))⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X esF) *
      Assn.block (pTab + esF.length * Z) ((d.capTab - esF.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.ey.2.2.1⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.ey.2.2.2) *
      Assn.list pEz (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaStepTwoInnerBody_meets {ws : ℕ} {prog : Program} {f evalTwoP insBatP : ℕ}
    {Teval : ℕ → ℕ → ℕ → ℕ} {Tins : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepTwoInnerBody evalTwoP insBatP))
    (heval : Meets ws prog evalTwoP ((zetaEvalTwoCandSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hins : Meets ws prog insBatP ((zetaInsertBatchSpec ws).withCost fun d _ =>
      Tins d.tw d.W d.ell d.cap d.qs.length))
    (hins_mono : ∀ tw W ell cap l1 l2, l1 ≤ l2 → Tins tw W ell cap l1 ≤ Tins tw W ell cap l2) :
    Meets ws prog f ((zetaStepTwoInnerBodySpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) + 100) := by
  sep_enter d with hcan hXB hYB hZB hBB hBW heyW hezW hs_ws hd_ws hl_ws hbase_inv hrep0 hes0_cap
      hcapTab hcapOut hws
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
  have hpEz_end : pEz + Z ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez).length = Z := encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez ≠ [] →
        pEz + (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; wr_omega))
    rwa [hlen] at this
  have hws_eval : d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W +
      (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by dsimp only [B, qW] at hws; wr_omega
  sep_apply (assn_encodeZetaEntry_split pEz)
  sep_step -- sz := mem[pEz]
  sep_step -- hz := mem[pEz + 1]
  sep_step -- lz := mem[pEz + 2]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsz hhz hlz
  subst sz; subst hz; subst lz
  sep_step -- pWz := pEz + 3
  sep_step -- pQz := pEz + qOff
  sep_apply (show Assn.list (pEz + 3 + (d.ell + 1) * (d.ell + 1))
      (encodeBKState d.tw d.W d.ez.2.2.2) =
    Assn.list (pEz + qOff) (encodeBKState d.tw d.W d.ez.2.2.2) from
    congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ez.2.2.2)) (by dsimp only [qOff, B]; wr_omega))
  sep_step -- sTot := sy + sz
  try subst sTot
  -- The digits of `d.ey.2.1 + d.ez.2.1` (`zetaDigits_add`): every partial sum fits in a word.
  obtain ⟨hdig_hi, hdig_lo⟩ := zetaDigits_add d.L d.ey.2.1 d.ez.2.1
  have hlq_le : (d.ey.2.1 % d.L + d.ez.2.1 % d.L) / d.L ≤ d.ey.2.1 % d.L + d.ez.2.1 % d.L :=
    Nat.div_le_self _ _
  have hlm_le : (d.ey.2.1 % d.L + d.ez.2.1 % d.L) % d.L ≤ d.ey.2.1 % d.L + d.ez.2.1 % d.L :=
    Nat.mod_le _ _
  have hhq_ws : d.ey.2.1 / d.L + d.ez.2.1 / d.L + (d.ey.2.1 % d.L + d.ez.2.1 % d.L) / d.L <
      2 ^ ws := hdig_hi ▸ hd_ws
  have hhi_ws : d.ey.2.1 / d.L + d.ez.2.1 / d.L < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hhq_ws
  sep_step -- lSum := ly + lz
  try subst lSum
  sep_step -- hTot := hy + hz + lSum / L
  try subst hTot
  sep_step -- lTot := lSum % L
  try subst lTot
  sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.Z,
    d.ey.2.2.1, d.ey.2.2.2, d.ez.2.2.1, d.ez.2.2.2, d.capOut⟩ : ZetaEvalTwoCandIn)
  sep_apply (show Assn.list (pEz + qOff) (encodeBKState d.tw d.W d.ez.2.2.2) =
    Assn.list (pEz + 3 + (d.ell + 1) * (d.ell + 1)) (encodeBKState d.tw d.W d.ez.2.2.2) from
    congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ez.2.2.2)) (by dsimp only [qOff, B]; wr_omega))
  sep_apply (assn_encodeZetaEntry_split pEz).symm
  rw [← hdig_hi, ← hdig_lo]
  have hqsOut_le : qsOut.length ≤ bkMaxStates d.tw d.W := bkStateSetRep_length_le ‹BKStateSetRep qsOut _›
  have hqsOut_cap : qsOut.length ≤ d.capOut := le_trans hqsOut_le hcapOut
  have hW_sub : (d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X ⊆ pairFinset d.X := Finset.inter_subset_right
  have hes_sub : ∀ e ∈ d.es0, e.2.2.1 ⊆ pairFinset d.X := fun e he => (hrep0.2.1 e he).1
  have hcaps : ∀ j ≤ qsOut.length,
      (zetaInsertBatchModel (d.ey.1 + d.ez.1) (d.ey.2.1 + d.ez.2.1)
        ((d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X) d.es0 (qsOut.take j)).length ≤ d.capTab := fun j _ =>
    le_trans (zetaInsertBatchModel_length_le_cap hXleB hbase_inv hrep0 hW_sub qsOut j) hcapTab
  have hws_ins : d.capTab * zetaEntryWords d.tw d.W d.ell + qsOut.length * bkStateWords d.tw d.W +
      zetaEntryWords d.tw d.W d.ell + zetaInsScrWords d.tw d.W + 128 < 2 ^ ws := by
    have : qsOut.length * qW ≤ d.capOut * qW := Nat.mul_le_mul_right qW hqsOut_cap
    dsimp only [Z, qW] at hws this; wr_omega
  sep_step from (⟨d.tw, d.W, d.ell, d.X, d.capTab, d.es0,
    d.ey.1 + d.ez.1, d.ey.2.1 + d.ez.2.1, (d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X, qsOut,
    d.L⟩ : ZetaInsertBatchIn)
  sep_apply (Assn.list_le_block (a := pWOut)
    (encodeClAdj_length B ⟨d.X, (d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X⟩))
  sep_apply (repack_pQOut2 pQOut d.capOut hqsOut_cap)
  have hcap_fin : (zetaInsertBatchModel (d.ey.1 + d.ez.1) (d.ey.2.1 + d.ez.2.1)
      ((d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X) d.es0 qsOut).length ≤ d.capTab := by
    simpa [List.take_length] using hcaps qsOut.length le_rfl
  have hTins_le : Tins d.tw d.W d.ell d.capTab qsOut.length ≤
      Tins d.tw d.W d.ell d.capTab (bkMaxStates d.tw d.W) :=
    hins_mono d.tw d.W d.ell d.capTab _ _ hqsOut_le
  sep_step -- return len

/-- Inner loop of `zetaStepTwo`: unpacks `pEy` once and sweeps `iz = 0 .. lenZ - 1` calling `bodyP`. -/
wram_def zetaStepTwoInner (bodyP : ℕ)
    (tw, W, ell, Z, qOff, qW, L, pTab, len0, pBag, kB, pEdges,
     pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pEy, pTabZ, lenZ,
     pWOut, pQOut, pCand, pEvalScr, pInsScr) {
  sy := mem[pEy]
  hy := mem[pEy + 1]
  ly := mem[pEy + 2]
  pWy := pEy + 3
  pQy := pEy + qOff
  len := len0
  iz := 0
  while iz < lenZ {
    pEz := pTabZ + iz * Z
    len := bodyP(tw, W, ell, qOff, qW, L, pTab, len, pBag, kB, pEdges,
      pAdhX, kX, pAdhY, kY, pAdhZ, kZ, sy, hy, ly, pWy, pQy, pEz,
      pWOut, pQOut, pCand, pEvalScr, pInsScr)
    iz := iz + 1
  }
  return len
}

structure ZetaStepTwoInnerIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  ey : ZetaEntry tw W
  esZ : List (ZetaEntry tw W)
  es0 : List (ZetaEntry tw W)
  baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepTwoInnerSpec (ws : ℕ) : Spec ZetaStepTwoInnerIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pEy : ℕ) (pTabZ : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pTab, d.es0.length, pBag, d.HB.verts.card,
          pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card, pEy, pTabZ, d.esZ.length,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.ey.2.2.1 ⊆ pairFinset d.Y ∧
        (∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset d.Z ∧ d.ey.1 + ez.1 < 2 ^ ws ∧
          (d.ey.2.1 + ez.2.1) / d.L < 2 ^ ws ∧ d.ey.2.1 % d.L + ez.2.1 % d.L < 2 ^ ws) ∧
        (∀ q₁ q₂ W', BKCharIso q₁ q₂ → d.baseFn q₁ W' = d.baseFn q₂ W') ∧
        ZetaTableRep d.tw d.W d.X d.es0 d.baseFn ∧
        d.es0.length ≤ d.capTab ∧
        d.esZ.length ≤ zetaMaxEntries d.tw d.W d.ell ∧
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
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pEy : ℕ) (pTabZ : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (es : List (ZetaEntry d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pTab, d.es0.length, pBag, d.HB.verts.card,
          pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card, pEy, pTabZ, d.esZ.length,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = es.length ∧ es.length ≤ d.capTab ∧
        ZetaTableRep d.tw d.W d.X es
          (zetaStepTwoInnerFn d.tw d.W d.HB d.X d.Y d.Z d.ey d.esZ d.baseFn d.esZ.length)⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X es) *
      Assn.block (pTab + es.length * Z) ((d.capTab - es.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def ZetaStepTwoInnerInv {tw W : ℕ} (HB : FinGraph) (X Y Z : Finset ℕ)
    (capTab : ℕ) (ey : ZetaEntry tw W) (esZ : List (ZetaEntry tw W))
    (baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal) (iz : ℕ) (es : List (ZetaEntry tw W)) : Prop :=
  iz ≤ esZ.length ∧ es.length ≤ capTab ∧
  ZetaTableRep tw W X es (zetaStepTwoInnerFn tw W HB X Y Z ey esZ baseFn iz)

theorem zetaStepTwoInner_meets {ws : ℕ} {prog : Program} {f bodyP : ℕ}
    {Tbody : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepTwoInner bodyP))
    (hbody : Meets ws prog bodyP ((zetaStepTwoInnerBodySpec ws).withCost fun d _ =>
      Tbody d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaStepTwoInnerSpec ws).withCost fun d _ =>
      d.esZ.length * (Tbody d.tw d.W d.ell d.capTab + 60) + 80) := by
  sep_enter d with hcan hXB hYB hZB hBB hBW heyW hesZ_ok hbase_inv hrep0 hes0_cap hesZ_max hcapTab hcapOut hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set B := d.ell + 1
  wr_set qOff := 3 + B * B
  wr_set qW := bkStateWords d.tw d.W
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
  have hpTabZ_end : 0 < d.esZ.length → pTabZ + d.esZ.length * Z ≤ 2 ^ ws := fun h => by
    have hlen : (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ).length = d.esZ.length * Z :=
        encodeZetaTable_length
    have := ‹encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ ≠ [] →
        pTabZ + (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h (by wr_omega)))
    rwa [hlen] at this
  have hws_body : d.capTab * zetaEntryWords d.tw d.W d.ell + d.capOut * bkStateWords d.tw d.W +
      zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
      (d.ell + 1) * (d.ell + 1) + 256 < 2 ^ ws := by dsimp only [Z, B, qW] at hws; exact hws
  generalize hsc : Tbody d.tw d.W d.ell d.capTab + 60 = stepC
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
  sep_step -- len := len0
  sep_step -- iz := 0
  sep_while (fun st : ℕ × List (ZetaEntry d.tw d.W) × ℕ =>
    (⟨[d.tw, d.W, d.ell, Z, qOff, qW, d.L, pTab, d.es0.length, pBag, d.HB.verts.card, pEdges,
        pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card, pEy, pTabZ, d.esZ.length,
        pWOut, pQOut, pCand, pEvalScr, pInsScr,
        d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L, pEy + 3, pEy + qOff, st.2.1.length, st.1, st.2.2],
      ZetaStepTwoInnerInv d.HB d.X d.Y d.Z d.capTab d.ey d.esZ d.baseFn st.1 st.2.1,
      (d.esZ.length - st.1) * stepC + 16,
      [Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X st.2.1),
       Assn.block (pTab + st.2.1.length * Z) ((d.capTab - st.2.1.length) * Z),
       Assn.list pBag (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdges (encodeClAdj B d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdhY (d.Y.sort (· ≤ ·)),
       Assn.list pAdhZ (d.Z.sort (· ≤ ·)),
       Assn.list pEy [d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L],
       Assn.list (pEy + 3) (encodeClAdj B ⟨d.Y, d.ey.2.2.1⟩),
       Assn.list (pEy + qOff) (encodeBKState d.tw d.W d.ey.2.2.2),
       Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ),
       Assn.block pWOut (B * B),
       Assn.block pQOut (d.capOut * qW),
       Assn.block pCand Z,
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.esZ.length - st.1)
    from (0, d.es0, 0)
    with ⟨iz, es, pEz0⟩
  · rw [ZetaStepTwoInnerInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_i⟩
    have hi_lt : iz < d.esZ.length := by wr_omega
    wr_set ez := d.esZ[iz]'hi_lt
    obtain ⟨hez_W, hs_ws, hd_ws, hl_ws⟩ := hesZ_ok ez (List.getElem_mem hi_lt)
    have hizZ_le : (iz + 1) * Z ≤ d.esZ.length * Z := Nat.mul_le_mul_right Z hi_lt
    have hpEz_lt : pTabZ + iz * Z < 2 ^ ws := by
      have := hpTabZ_end (by wr_omega)
      have : iz * Z + Z = (iz + 1) * Z := by ring
      wr_omega
    sep_step -- pEz := pTabZ + iz * Z
    subst pEz
    sep_apply (assn_encodeZetaTable_split_at pTabZ hi_lt)
    have hinv_iz := zetaStepTwoInnerFn_iso_inv (HB := d.HB) (X := d.X) (Y := d.Y) (Z := d.Z)
      (ey := d.ey) (esZ := d.esZ) hbase_inv iz
    sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.Z, d.ey, ez, es,
      zetaStepTwoInnerFn d.tw d.W d.HB d.X d.Y d.Z d.ey d.esZ d.baseFn iz, d.capTab,
          d.capOut, d.L⟩ :
      ZetaStepTwoInnerBodyIn)
    sep_apply (assn_encodeZetaTable_split_at pTabZ hi_lt).symm
    wr_set es' := zetaInsertBatchModel (d.ey.1 + ez.1) (d.ey.2.1 + ez.2.1)
      ((d.ey.2.2.1 ∪ ez.2.2.1) ∩ pairFinset d.X) es qsOut
    have hrep_next : ZetaTableRep d.tw d.W d.X es'
        (zetaStepTwoInnerFn d.tw d.W d.HB d.X d.Y d.Z d.ey d.esZ d.baseFn (iz + 1)) := by
      rw [← zetaStepTwoInnerFn_succ hi_lt ‹BKStateSetRep qsOut _›]
      exact zetaInsertBatchModel_rep hinv_iz hrep_i Finset.inter_subset_right qsOut
    have hinv' : ZetaStepTwoInnerInv d.HB d.X d.Y d.Z d.capTab d.ey d.esZ d.baseFn (iz + 1) es' := by
      rw [ZetaStepTwoInnerInv_def]; exact ⟨by wr_omega, ‹es'.length ≤ d.capTab›, hrep_next⟩
    have hstep_split : ((d.esZ.length : ℤ) - (iz : ℤ)) * (stepC : ℤ) =
        ((d.esZ.length : ℤ) - ((iz + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- iz := iz + 1
  · rw [ZetaStepTwoInnerInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_end⟩
    have hi_eq : iz = d.esZ.length := by wr_omega
    subst hi_eq
    sep_apply (show Assn.list (pEy + qOff) (encodeBKState d.tw d.W d.ey.2.2.2) =
      Assn.list (pEy + 3 + (d.ell + 1) * (d.ell + 1)) (encodeBKState d.tw d.W d.ey.2.2.2) from
      congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ey.2.2.2)) (by dsimp only [qOff, B]; wr_omega))
    sep_apply (assn_encodeZetaEntry_split pEy).symm
    sep_step -- return len
  · rw [ZetaStepTwoInnerInv_def]
    refine ⟨Nat.zero_le _, hes0_cap, ?_⟩
    rw [zetaStepTwoInnerFn_zero]; exact hrep0

/-- Outer loop of `zetaStepTwo`: populates `pTab` at a 2-child prefix node by sweeping `pTabY`
and calling `innerP` (`zetaStepTwoInner`) on `pTabZ`. -/
wram_def zetaStepTwo (innerP : ℕ)
    (tw, W, ell, Z, qOff, qW, L, pTab, pBag, kB, pEdges,
     pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pTabY, lenY, pTabZ, lenZ,
     pWOut, pQOut, pCand, pEvalScr, pInsScr) {
  len := 0
  iy := 0
  while iy < lenY {
    pEy := pTabY + iy * Z
    len := innerP(tw, W, ell, Z, qOff, qW, L, pTab, len, pBag, kB, pEdges,
      pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pEy, pTabZ, lenZ,
      pWOut, pQOut, pCand, pEvalScr, pInsScr)
    iy := iy + 1
  }
  return len
}

structure ZetaStepTwoIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  esY : List (ZetaEntry tw W)
  esZ : List (ZetaEntry tw W)
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaStepTwoSpec (ws : ℕ) : Spec ZetaStepTwoIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pTabY : ℕ) (pTabZ : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pTab, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pTabY, d.esY.length, pTabZ, d.esZ.length,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset d.Y) ∧
        (∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset d.Z) ∧
        (∀ ey ∈ d.esY, ∀ ez ∈ d.esZ, ey.1 + ez.1 < 2 ^ ws ∧ (ey.2.1 + ez.2.1) / d.L < 2 ^ ws ∧
          ey.2.1 % d.L + ez.2.1 % d.L < 2 ^ ws) ∧
        d.esY.length ≤ zetaMaxEntries d.tw d.W d.ell ∧
        d.esZ.length ≤ zetaMaxEntries d.tw d.W d.ell ∧
        zetaMaxEntries d.tw d.W d.ell ≤ d.capTab ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.block pTab (d.capTab * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args lenOut =>
    ⨆ (pTab : ℕ) (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pTabY : ℕ) (pTabZ : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (es : List (ZetaEntry d.tw d.W)),
      let Z := zetaEntryWords d.tw d.W d.ell
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pTab, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pTabY, d.esY.length, pTabZ, d.esZ.length,
          pWOut, pQOut, pCand, pEvalScr, pInsScr] ∧
        lenOut = es.length ∧ es.length ≤ d.capTab ∧
        ZetaTableRep d.tw d.W d.X es
          (zetaStepTwoFn d.tw d.W d.HB d.X d.Y d.Z d.esY d.esZ d.esY.length)⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X es) *
      Assn.block (pTab + es.length * Z) ((d.capTab - es.length) * Z) *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pCand Z *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def ZetaStepTwoInv {tw W : ℕ} (HB : FinGraph) (X Y Z : Finset ℕ) (capTab : ℕ)
    (esY esZ : List (ZetaEntry tw W)) (iy : ℕ) (es : List (ZetaEntry tw W)) : Prop :=
  iy ≤ esY.length ∧ es.length ≤ capTab ∧
  ZetaTableRep tw W X es (zetaStepTwoFn tw W HB X Y Z esY esZ iy)

theorem zetaStepTwo_meets {ws : ℕ} {prog : Program} {f innerP : ℕ}
    {Tinner : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaStepTwo innerP))
    (hinner : Meets ws prog innerP ((zetaStepTwoInnerSpec ws).withCost fun d _ =>
      Tinner d.tw d.W d.ell d.capTab d.esZ.length)) :
    Meets ws prog f ((zetaStepTwoSpec ws).withCost fun d _ =>
      d.esY.length * (Tinner d.tw d.W d.ell d.capTab d.esZ.length + 60) + 60) := by
  sep_enter d with hcan hXB hYB hZB hBB hBW hesY_W hesZ_W hsum_ws hesY_max hesZ_max hcapTab hcapOut hws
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
  have hws_inner : d.capTab * zetaEntryWords d.tw d.W d.ell + d.capOut * bkStateWords d.tw d.W +
      zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
      (d.ell + 1) * (d.ell + 1) + 256 < 2 ^ ws := by dsimp only [Z, B, qW] at hws; exact hws
  generalize hsc : Tinner d.tw d.W d.ell d.capTab d.esZ.length + 60 = stepC
  sep_step -- len := 0
  sep_step -- iy := 0
  sep_apply (show Assn.block pTab (d.capTab * Z) =
    Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X []) *
    Assn.block (pTab + ([] : List (ZetaEntry d.tw d.W)).length * Z)
      ((d.capTab - ([] : List (ZetaEntry d.tw d.W)).length) * Z) from by
    simp [encodeZetaTable])
  sep_while (fun st : ℕ × List (ZetaEntry d.tw d.W) × ℕ =>
    (⟨[d.tw, d.W, d.ell, Z, qOff, qW, d.L, pTab, pBag, d.HB.verts.card, pEdges,
        pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
        pTabY, d.esY.length, pTabZ, d.esZ.length,
        pWOut, pQOut, pCand, pEvalScr, pInsScr,
        st.2.1.length, st.1, st.2.2],
      ZetaStepTwoInv d.HB d.X d.Y d.Z d.capTab d.esY d.esZ st.1 st.2.1,
      (d.esY.length - st.1) * stepC + 16,
      [Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.X st.2.1),
       Assn.block (pTab + st.2.1.length * Z) ((d.capTab - st.2.1.length) * Z),
       Assn.list pBag (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdges (encodeClAdj B d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdhY (d.Y.sort (· ≤ ·)),
       Assn.list pAdhZ (d.Z.sort (· ≤ ·)),
       Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY),
       Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ),
       Assn.block pWOut (B * B),
       Assn.block pQOut (d.capOut * qW),
       Assn.block pCand Z,
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.esY.length - st.1)
    from (0, [], 0)
    with ⟨iy, es, pEy0⟩
  · rw [ZetaStepTwoInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_i⟩
    have hi_lt : iy < d.esY.length := by wr_omega
    wr_set ey := d.esY[iy]'hi_lt
    have hey_mem : ey ∈ d.esY := List.getElem_mem hi_lt
    have hey_W : ey.2.2.1 ⊆ pairFinset d.Y := hesY_W ey hey_mem
    have hesZ_ok : ∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset d.Z ∧ ey.1 + ez.1 < 2 ^ ws ∧
        (ey.2.1 + ez.2.1) / d.L < 2 ^ ws ∧ ey.2.1 % d.L + ez.2.1 % d.L < 2 ^ ws :=
      fun ez hez => ⟨hesZ_W ez hez, hsum_ws ey hey_mem ez hez⟩
    have hiyZ_le : (iy + 1) * Z ≤ d.esY.length * Z := Nat.mul_le_mul_right Z hi_lt
    have hpEy_lt : pTabY + iy * Z < 2 ^ ws := by
      have := hpTabY_end (by wr_omega)
      have : iy * Z + Z = (iy + 1) * Z := by ring
      wr_omega
    sep_step -- pEy := pTabY + iy * Z
    subst pEy
    sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt)
    have hbase_inv := zetaStepTwoFn_iso_inv d.tw d.W d.HB d.X d.Y d.Z d.esY d.esZ iy
    sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.Z, ey, d.esZ, es,
      zetaStepTwoFn d.tw d.W d.HB d.X d.Y d.Z d.esY d.esZ iy, d.capTab, d.capOut, d.L⟩ :
      ZetaStepTwoInnerIn)
    sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt).symm
    have hrep_next : ZetaTableRep d.tw d.W d.X es_1
        (zetaStepTwoFn d.tw d.W d.HB d.X d.Y d.Z d.esY d.esZ (iy + 1)) := by
      rw [← zetaStepTwoFn_succ hi_lt]; exact ‹ZetaTableRep d.tw d.W d.X es_1 _›
    have hinv' : ZetaStepTwoInv d.HB d.X d.Y d.Z d.capTab d.esY d.esZ (iy + 1) es_1 := by
      rw [ZetaStepTwoInv_def]; exact ⟨by wr_omega, ‹es_1.length ≤ d.capTab›, hrep_next⟩
    have hstep_split : ((d.esY.length : ℤ) - (iy : ℤ)) * (stepC : ℤ) =
        ((d.esY.length : ℤ) - ((iy + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- iy := iy + 1
  · rw [ZetaStepTwoInv_def] at hinv
    rcases hinv with ⟨hi_le, hes_cap, hrep_end⟩
    have hi_eq : iy = d.esY.length := by wr_omega
    subst hi_eq
    sep_step -- return len
  · rw [ZetaStepTwoInv_def]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [zetaStepTwoFn_zero]; exact zetaTableRep_empty d.tw d.W d.X

/-! ### 2.5 Composed Deterministic Module `zetaStepMod` -/

/-- Parameter-free deterministic module for the four per-node `zetaDP` transition loops. -/
def zetaStepMod : Module String :=
  ⟨[
    ("zetaStepAppBody", fun i => zetaStepAppBody (i "zetaEvalAppOne") (i "zetaInsertBatch")),
    ("zetaStepApp", fun i => zetaStepApp (i "zetaStepAppBody")),
    ("zetaStepLeaf", fun i => zetaStepLeaf (i "zetaEvalLeaf") (i "zetaInsertBatch")),
    ("zetaStepOneBody", fun i => zetaStepOneBody (i "zetaEvalOneCand") (i "zetaInsertBatch")),
    ("zetaStepOne", fun i => zetaStepOne (i "zetaStepOneBody")),
    ("zetaStepTwoInnerBody", fun i => zetaStepTwoInnerBody (i "zetaEvalTwoCand") (i "zetaInsertBatch")),
    ("zetaStepTwoInner", fun i => zetaStepTwoInner (i "zetaStepTwoInnerBody")),
    ("zetaStepTwo", fun i => zetaStepTwo (i "zetaStepTwoInner"))
  ]⟩

theorem zetaStepMod_noRand : zetaStepMod.NoRand := by
  unfold zetaStepMod; wram_no_rand

end ZetaStepProcs

end MinorDecomp.Dyn
