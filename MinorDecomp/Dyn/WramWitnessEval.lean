module

public import MinorDecomp.Dyn.WramWitnessWorker2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Full Witness Automaton Transition Evaluator (`witEval`)

Assembles `witEvalOnePi` (`O(B^3 + Q + 1)`), `witEvalLoop`, `witEval` (meeting `tdAutEvalSpec` for
`hornerWitnessAutomatonOf` in `O(P * (B^3 + Q + 1) + 1)` time), and the deterministic Word-RAM
module `witnessEvalMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: `witEvalOnePi` Dispatcher (`O(B^3 + Q + 1)`) -/

section WramWitEvalOnePi

wram_def witEvalOnePi (prepP fillConstP pi0P pi1P pi2P : ℕ)
    (arity, pBagX, lenB, pEdgesX, pAdhX, kX, pAdh1, k1, pAdh2, k2,
     pState1, pState2, pOutBase, pOutWitRow, pCtx, idx, pScr) {
  _r := prepP(arity, pBagX, lenB, pEdgesX, pAdhX, kX, pCtx, idx, pScr)
  ell := mem[pCtx]
  n := mem[pCtx + 1]
  Q := mem[pCtx + 3]
  qInit := mem[pCtx + 4]
  P := mem[pCtx + 5]
  pow3 := mem[pCtx + 6]
  B := ell + 1
  pDelta := pCtx + 8 + n
  pColBag := pScr + 3 * B
  pSt := pScr + 5 * B
  pBornVerts := pScr + 6 * B
  pCodes := pScr + 7 * B
  pMeta := pScr + 8 * B + B * B
  nBorn := mem[pMeta]
  nItems := mem[pMeta + 1]
  qL0 := mem[pMeta + 2]
  bagCode := mem[pMeta + 3]
  _r := fillConstP(pOutWitRow, Q, n)
  if arity == 0 {
    _r := pi0P(pDelta, Q, qInit, bagCode, qL0, pBornVerts, nBorn, pCodes, nItems, pOutBase, pOutWitRow)
  } else {
    if arity == 1 {
      _r := pi1P(pBagX, lenB, pColBag, pAdh1, k1, B, pSt, pState1, P,
                 pDelta, Q, qInit, pow3, bagCode, qL0, n,
                 pBornVerts, nBorn, pCodes, nItems, pOutBase, pOutWitRow)
    } else {
      _r := pi2P(pBagX, lenB, pColBag, pAdh1, k1, pAdh2, k2, B, pSt, pState1, pState2, P,
                 pDelta, Q, qInit, pow3, bagCode, qL0, n,
                 pBornVerts, nBorn, pCodes, nItems, pOutBase, pOutWitRow)
    }
  }
  return 0
}

def witEvalOnePiSpec (ws ℓ numColors : ℕ) : Spec (WitEvalOnePiIn ℓ numColors) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pAdh1 : ℕ) (pAdh2 : ℕ)
      (pState1 : ℕ) (pState2 : ℕ) (pOutBase : ℕ) (pOutWitRow : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := ℓ + 1
      let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
      let Q := d.A.numStates
      let S := localColCount ℓ * (1 + Q)
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card,
          pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, pState1, pState2,
          pOutBase, pOutWitRow, pCtx, d.idx, pScr] ∧
        d.arity ≤ 2 ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧
        d.X ⊆ d.HB.verts ∧ d.Y₁ ⊆ d.HB.verts ∧ d.Y₂ ⊆ d.HB.verts ∧
        (∀ v ∈ d.HB.verts, v < d.n) ∧ d.idx < localColCount ℓ ∧
        (d.arity ≥ 1 → ∀ π t a, d.q₁.wit π t = some a → a < d.n) ∧
        (d.arity = 2 → ∀ π t a, d.q₂.wit π t = some a → a < d.n) ∧
        d.n + S + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)) *
      (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) *
      (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1) *
      Assn.block pOutBase 1 *
      Assn.block pOutWitRow Q *
      Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A) *
      Assn.block pScr (witEvalScrWords ℓ)
  post := fun d args o =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pAdh1 : ℕ) (pAdh2 : ℕ)
      (pState1 : ℕ) (pState2 : ℕ) (pOutBase : ℕ) (pOutWitRow : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := ℓ + 1
      let Q := d.A.numStates
      let π := hornerDecodeLocalCol ℓ d.idx
      let qOut := witOrderedResult d
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card,
          pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, pState1, pState2,
          pOutBase, pOutWitRow, pCtx, d.idx, pScr] ∧
        o = 0⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)) *
      (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) *
      (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1) *
      (pOutBase ↦ (qOut.base π).1) *
      Assn.list pOutWitRow ((List.finRange Q).map fun s => encodeOptWit d.n (qOut.wit π s)) *
      Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A) *
      Assn.block pScr (witEvalScrWords ℓ)

set_option maxHeartbeats 1200000 in
theorem witEvalOnePi_meets {ws ℓ numColors : ℕ} {prog : Program}
    {f prepP fillConstP pi0P pi1P pi2P : ℕ}
    (hp_proc : prog.procs[f]? = some (witEvalOnePi prepP fillConstP pi0P pi1P pi2P))
    (hprep : Meets ws prog prepP ((witPrepLocalSpec ws ℓ numColors).withCost fun _ _ =>
      420 * (ℓ + 1) * (ℓ + 1) + 1000 * (ℓ + 1) + 700))
    (hfill : Meets ws prog fillConstP ((witFillConstSpec ws).withCost fun (len, _) _ => 45 * len + 25))
    (h0 : Meets ws prog pi0P ((witEvalOnePi0Spec ws ℓ numColors).withCost fun _ _ =>
      80 * (ℓ + 1) * ((ℓ + 1) + (ℓ + 1) * (ℓ + 1)) + 150 * (ℓ + 1) + 200))
    (h1 : Meets ws prog pi1P ((witEvalOnePi1Spec ws ℓ numColors).withCost fun d _ =>
      80 * (ℓ + 1) * ((ℓ + 1) + (ℓ + 1) * (ℓ + 1)) + 50 * (ℓ + 1) * (ℓ + 1) + 330 * (ℓ + 1) +
        170 * d.A.numStates + 400))
    (h2 : Meets ws prog pi2P ((witEvalOnePi2Spec ws ℓ numColors).withCost fun d _ =>
      80 * (ℓ + 1) * ((ℓ + 1) + (ℓ + 1) * (ℓ + 1)) + 100 * (ℓ + 1) * (ℓ + 1) + 510 * (ℓ + 1) +
        330 * d.A.numStates + 700)) :
    Meets ws prog f ((witEvalOnePiSpec ws ℓ numColors).withCost fun d _ => witOnePiCost ℓ d.A.numStates) := by
  sep_enter d with har_le hcan hBcard hXB hY1B hY2B hB_lt hidx hq1_lt hq2_lt hws
  sep_apply (show Assn.block pScr (witEvalScrWords ℓ) =
      ⨆ lScr : List ℕ, ⌜lScr.length = witEvalScrWords ℓ⌝ * Assn.list pScr lScr from rfl)
  sep_words
  let B := ℓ + 1
  let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
  let Q := d.A.numStates
  let P := localColCount ℓ
  let S := P * (1 + Q)
  have hQ_pos : 0 < Q := Fin.pos d.A.init
  have hB_pos : 0 < B := Nat.succ_pos ℓ
  have hP_pos : 0 < P := Nat.pow_pos hB_pos
  have hP_le_S : P ≤ S := Nat.le_mul_of_pos_right P (by wr_omega)
  have hQ_le_S : Q ≤ S := by
    have h1' : 1 * Q ≤ P * Q := Nat.mul_le_mul_right Q hP_pos
    have h2' : P * Q ≤ P * (1 + Q) := Nat.mul_le_mul_left P (by wr_omega)
    wr_omega
  have hws_prep : d.n + P + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws := by
    dsimp only [P, S, σ, Q] at hws hP_le_S ⊢; wr_omega
  obtain ⟨hlc_ws, hB_ws, hpow3_ws, hcap_ws, hsig_ws, hrc_ws, hpowB_ws⟩ := prep_ws_bounds hQ_pos hws_prep
  have hctx_len : (witCtxList ℓ d.n numColors d.vcol d.A).length = 8 + d.n + σ * 2 * Q * Q := by
    simp [witCtxList, encodeWitDelta_length, σ, Q]; wr_omega
  have hpCtx_end : pCtx + (8 + d.n + σ * 2 * Q * Q) ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpScr_end : pScr + witEvalScrWords ℓ ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by rw [h]; exact witEvalScrWords_pos ℓ)); wr_omega
  have hpScr_in : pScr + 8 * (ℓ + 1) + (ℓ + 1) * (ℓ + 1) < 2 ^ ws := by
    unfold witEvalScrWords at hpScr_end; wr_omega
  sep_apply (Assn.list_le_block (a := pScr) h)
  sep_step from (⟨d.n, d.vcol, d.A, d.arity, d.HB, d.X, d.idx⟩ : WitPrepLocalIn ℓ numColors)
  let π := hornerDecodeLocalCol ℓ d.idx
  let colMap := extendLocalCol ℓ d.HB.verts d.X π
  let J_eff := if d.arity = 0 then graphEdgesFinset (leafBG d.HB d.X) else d.HB.edges
  let born := (d.HB.verts \ d.X).sort (· ≤ ·)
  let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X J_eff colMap
  let codes := items.map fun p => p.2.1
  have hborn_le_B : born.length ≤ B := by
    simp only [born, Finset.length_sort]; exact le_trans (Finset.card_le_card Finset.sdiff_subset) hBcard
  have hcodes_le_cap : codes.length ≤ B + B * B := by
    have hsub : J_eff ⊆ d.HB.edges := by
      dsimp only [J_eff]; split_ifs
      · exact graphEdgesFinset_leafBG_sub d.HB d.X
      · exact Finset.Subset.rfl
    have h1' := sortedEdgePairs_sub_len_le hcan hBcard hsub
    simp only [codes, items, localAttachCodes, List.length_map, List.length_append]
    exact Nat.add_le_add hborn_le_B h1'
  have hσ_pos : 0 < σ := by unfold σ treeAlphabetSize; positivity
  have hscr_def : witEvalScrWords ℓ = 8 * B + B * B + 4 := rfl
  have hmeta_end : pScr + 8 * B + B * B + 4 ≤ 2 ^ ws := by wr_omega
  have hpCtx_8n : pCtx + 8 + d.n < 2 ^ ws := by
    have : 0 < σ * 2 * Q * Q := by positivity
    wr_omega
  have hQ_ws : Q + 16 < 2 ^ ws := by dsimp only [Q, P, S] at hQ_le_S hws ⊢; wr_omega
  have hn_ws : d.n < 2 ^ ws := by wr_omega
  sep_apply (witCtxList_split_assn pCtx ℓ d.n numColors d.vcol d.A)
  sep_step -- ell
  sep_step -- n
  sep_step -- Q
  sep_step -- qInit
  sep_step -- P
  sep_step -- pow3
  (try subst ell); (try subst n); (try subst Q_1); (try subst qInit); (try subst P_1); (try subst pow3)
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  sep_step -- B
  sep_step -- pDelta
  sep_step -- pColBag
  sep_step -- pSt
  sep_step -- pBornVerts
  sep_step -- pCodes
  sep_step -- pMeta
  (try subst pDelta); (try subst pColBag); (try subst pSt); (try subst pBornVerts); (try subst pCodes); (try subst pMeta)
  sep_step -- nBorn
  sep_step -- nItems
  sep_step -- qL0
  sep_step -- bagCode
  (try subst nBorn); (try subst nItems); (try subst qL0); (try subst bagCode)
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  sep_step from (Q, d.n)
  have hrepack := repack_witEval_scratch pScr ℓ
    ((d.HB.verts.sort (· ≤ ·)).map fun v => (colMap v).1)
    ((d.HB.verts.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0)
    born codes
    [born.length, codes.length,
      (runChain d.A (items.map fun p => (p.2, fun _ => false))).1,
      (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1]
    d.HB.verts.card born.length codes.length
    (by simp [Finset.length_sort]) (by simp [Finset.length_sort]) hBcard rfl hborn_le_B rfl hcodes_le_cap rfl
  sep_step -- if arity == 0
  · have har0 : d.arity = 0 := hcond
    have hJ0 : (if d.arity = 0 then graphEdgesFinset (leafBG d.HB d.X) else d.HB.edges) =
        graphEdgesFinset (leafBG d.HB d.X) := by simp [har0]
    have hws0 : d.n + ((d.HB.verts \ d.X).sort (· ≤ ·)).length +
        ((localAttachCodes ℓ numColors d.vcol d.HB.verts d.X (graphEdgesFinset (leafBG d.HB d.X))
          (extendLocalCol ℓ d.HB.verts d.X (hornerDecodeLocalCol ℓ d.idx))).map fun p => p.2.1).length +
        σ * 2 * Q * Q + 64 < 2 ^ ws := by
      have hc0 : ((localAttachCodes ℓ numColors d.vcol d.HB.verts d.X (graphEdgesFinset (leafBG d.HB d.X))
          (extendLocalCol ℓ d.HB.verts d.X (hornerDecodeLocalCol ℓ d.idx))).map fun p => p.2.1).length = codes.length := by
        dsimp only [codes, items, colMap, J_eff, π]; simp only [har0, ↓reduceIte]
      have h1 : ((d.HB.verts \ d.X).sort (· ≤ ·)).length ≤ B := hborn_le_B
      have h2 : codes.length ≤ B + B * B := hcodes_le_cap
      rw [hc0]
      dsimp only [B, σ, Q] at h1 h2 hws_prep hscr_def ⊢; wr_omega
    dsimp only [codes, items, J_eff, colMap, π] at hrepack
    rw [hJ0] at hrepack ⊢
    sep_step from d
    sep_apply hrepack
    sep_apply (witCtxList_split_assn pCtx ℓ d.n numColors d.vcol d.A).symm
    sep_step -- return 0
    have hB2_nn : (0 : ℤ) ≤ ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 1) := by positivity
    unfold witOnePiCost; dsimp only [Q]; push_cast; wr_linarith
  · have har_ge1 : d.arity ≥ 1 := by wr_omega
    have hJ_ne0 : (if d.arity = 0 then graphEdgesFinset (leafBG d.HB d.X) else d.HB.edges) = d.HB.edges := by
      simp [show d.arity ≠ 0 by wr_omega]
    dsimp only [codes, items, J_eff, colMap, π] at hrepack
    rw [hJ_ne0] at hrepack ⊢
    have hq1_lt' : ∀ π' t a, d.q₁.wit π' t = some a → a < d.n := hq1_lt har_ge1
    sep_step -- if arity == 1
    · have har1 : d.arity = 1 := hcond_1
      sep_apply (show (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) =
          Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) by simp [har_ge1])
      sep_step from d
      sep_apply (show Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) =
          (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) by simp [har_ge1])
      sep_apply hrepack
      sep_apply (witCtxList_split_assn pCtx ℓ d.n numColors d.vcol d.A).symm
      sep_step -- return 0
      have hB2_nn : (0 : ℤ) ≤ ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 1) := by positivity
      unfold witOnePiCost; dsimp only [Q]; push_cast; wr_linarith
    · have har2 : d.arity = 2 := by wr_omega
      have hq2_lt' : ∀ π' t a, d.q₂.wit π' t = some a → a < d.n := hq2_lt har2
      sep_apply (show (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) =
          Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) by simp [har_ge1])
      sep_apply (show (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1) =
          Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) by simp [har2])
      sep_step from d
      sep_apply (show Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) =
          (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) by simp [har_ge1])
      sep_apply (show Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) =
          (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1) by simp [har2])
      sep_apply hrepack
      sep_apply (witCtxList_split_assn pCtx ℓ d.n numColors d.vcol d.A).symm
      sep_step -- return 0
      have hB2_nn : (0 : ℤ) ≤ ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 1) := by positivity
      unfold witOnePiCost; dsimp only [Q]; push_cast; wr_linarith

end WramWitEvalOnePi

/-! ## Section 2: `witEvalLoop`, `witEval` (Meeting `tdAutEvalSpec`), and `witnessEvalMod` -/

section WramWitEval

/-- Loops over all `idx = 0 .. P - 1` calling `onePiP` to fill `pStateOut[0..P*(1+Q))`. -/
wram_def witEvalLoop (onePiP : ℕ)
    (arity, pBagX, lenB, pEdgesX, pAdhX, kX, pAdh1, k1, pAdh2, k2,
     pState1, pState2, pStateOut, pCtx, pScr, P, Q) {
  idx := 0
  while idx < P {
    pOB := pStateOut + idx
    pOW := pStateOut + P + idx * Q
    _r := onePiP(arity, pBagX, lenB, pEdgesX, pAdhX, kX, pAdh1, k1, pAdh2, k2,
                 pState1, pState2, pOB, pOW, pCtx, idx, pScr)
    idx := idx + 1
  }
  return 0
}

def witEvalLoopSpec (ws ℓ numColors : ℕ) : Spec (WitEvalOnePiIn ℓ numColors) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pAdh1 : ℕ) (pAdh2 : ℕ)
      (pState1 : ℕ) (pState2 : ℕ) (pStateOut : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := ℓ + 1
      let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
      let Q := d.A.numStates
      let P := localColCount ℓ
      let S := P * (1 + Q)
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card,
          pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, pState1, pState2, pStateOut, pCtx, pScr, P, Q] ∧
        d.arity ≤ 2 ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧
        d.X ⊆ d.HB.verts ∧ d.Y₁ ⊆ d.HB.verts ∧ d.Y₂ ⊆ d.HB.verts ∧
        (∀ v ∈ d.HB.verts, v < d.n) ∧
        (d.arity ≥ 1 → ∀ π t a, d.q₁.wit π t = some a → a < d.n) ∧
        (d.arity = 2 → ∀ π t a, d.q₂.wit π t = some a → a < d.n) ∧
        d.n + S + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)) *
      (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) *
      (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1) *
      Assn.block pStateOut S *
      Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A) *
      Assn.block pScr (witEvalScrWords ℓ)
  post := fun d args o =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pAdh1 : ℕ) (pAdh2 : ℕ)
      (pState1 : ℕ) (pState2 : ℕ) (pStateOut : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := ℓ + 1
      let Q := d.A.numStates
      let P := localColCount ℓ
      let qOut := witOrderedResult d
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card,
          pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, pState1, pState2, pStateOut, pCtx, pScr, P, Q] ∧
        o = 0⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)) *
      (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1) *
      (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1) *
      Assn.list pStateOut (encodeWitState ℓ d.n Q qOut) *
      Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A) *
      Assn.block pScr (witEvalScrWords ℓ)

private lemma witFlat_take_step {ℓ n Q : ℕ} (q : WitnessStateOf ℓ Q) {k : ℕ}
    (hk : k < localColCount ℓ) :
    let wf := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)
    wf.take ((k + 1) * Q) =
      wf.take (k * Q) ++ (List.finRange Q).map fun s => encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ k) s) := by
  intro wf
  have h1 : ∀ j, j ≤ localColCount ℓ →
      wf.take (j * Q) =
        ((List.range j).flatMap fun i =>
          (List.finRange Q).map fun s => encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ i) s)) := by
    intro j hj
    have hsplit : hornerLocalCols ℓ =
        ((List.range j).map (hornerDecodeLocalCol ℓ)) ++
        ((List.range (localColCount ℓ)).drop j).map (hornerDecodeLocalCol ℓ) := by
      unfold hornerLocalCols
      rw [← List.map_append]
      congr 1
      have ht : (List.range (localColCount ℓ)).take j = List.range j := by
        rw [List.take_range, Nat.min_eq_left hj]
      rw [← ht, List.take_append_drop]
    have hwf : wf =
        ((List.range j).flatMap fun i =>
          (List.finRange Q).map fun s => encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ i) s)) ++
        (((List.range (localColCount ℓ)).drop j).map (hornerDecodeLocalCol ℓ)).flatMap fun π =>
          (List.finRange Q).map fun s => encodeOptWit n (q.wit π s) := by
      dsimp only [wf]; rw [hsplit, List.flatMap_append, List.flatMap_map]
    have hlen_l : ((List.range j).flatMap fun i =>
        (List.finRange Q).map fun s => encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ i) s)).length = j * Q := by
      rw [List.length_flatMap]; simp
    rw [hwf, List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  rw [h1 (k + 1) (by wr_omega), h1 k (by wr_omega), List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

set_option maxHeartbeats 800000 in
theorem witEvalLoop_meets {ws ℓ numColors : ℕ} {prog : Program} {f onePiP : ℕ}
    (hp : prog.procs[f]? = some (witEvalLoop onePiP))
    (hone : Meets ws prog onePiP ((witEvalOnePiSpec ws ℓ numColors).withCost fun d _ =>
      witOnePiCost ℓ d.A.numStates)) :
    Meets ws prog f ((witEvalLoopSpec ws ℓ numColors).withCost fun d _ =>
      localColCount ℓ * (witOnePiCost ℓ d.A.numStates + 120) + 80) := by
  sep_enter d with har_le hcan hBcard hXsub hY1sub hY2sub hV_lt hq1_ok hq2_ok hws
  let B := ℓ + 1
  let Q := d.A.numStates
  let P := localColCount ℓ
  let S := P * (1 + Q)
  sep_apply (show Assn.block pStateOut S = ⨆ lOut : List ℕ, ⌜lOut.length = S⌝ * Assn.list pStateOut lOut from rfl)
  sep_words
  have hQ_pos : 0 < Q := Fin.pos d.A.init
  have hB_pos : 0 < B := Nat.succ_pos ℓ
  have hP_pos : 0 < P := Nat.pow_pos hB_pos
  have hPQ_add : P + P * Q = S := by dsimp only [S]; ring
  have hP_le_S : P ≤ S := Nat.le_mul_of_pos_right P (by wr_omega)
  have hpOut_end : pStateOut + S ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by rw [h]; exact Nat.mul_pos hP_pos (by wr_omega))); wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_apply (Assn.list_le_block (a := pStateOut) h)
  have hout_split : Assn.block pStateOut S = Assn.block pStateOut P * Assn.block (pStateOut + P) (P * Q) := by
    rw [← hPQ_add, Assn.block_add]
  sep_apply hout_split
  let qOut := witOrderedResult d
  wr_set baseOut := (hornerLocalCols ℓ).map fun π => (qOut.base π).1
  wr_set witFlat := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit d.n (qOut.wit π s)
  have hbase_len : baseOut.length = P := by simp [baseOut, hornerLocalCols, P]
  have hwit_len : witFlat.length = P * Q := by
    have hlen := encodeWitState_length ℓ d.n Q qOut
    unfold encodeWitState at hlen; rw [List.length_append] at hlen
    change baseOut.length + witFlat.length = S at hlen
    rw [hbase_len, ← hPQ_add] at hlen; wr_omega
  sep_step -- idx := 0
  sep_apply (show Assn.block pStateOut P = Assn.list pStateOut (baseOut.take 0) * Assn.block (pStateOut + 0) (P - 0) by simp)
  sep_apply (show Assn.block (pStateOut + P) (P * Q) =
      Assn.list (pStateOut + P) (witFlat.take (0 * Q)) * Assn.block (pStateOut + P + 0 * Q) ((P - 0) * Q) by simp)
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    (⟨[d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card,
        pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, pState1, pState2, pStateOut, pCtx, pScr, P, Q,
        k, st.2.1, st.2.2.1, st.2.2.2],
      k ≤ P,
      (P - k) * (witOnePiCost ℓ Q + 120) + 30,
      [Assn.list pBagX (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdgesX (encodeClAdj B d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)),
       Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)),
       (if d.arity ≥ 1 then Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) else 1),
       (if d.arity = 2 then Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) else 1),
       Assn.list pStateOut (baseOut.take k),
       Assn.block (pStateOut + k) (P - k),
       Assn.list (pStateOut + P) (witFlat.take (k * Q)),
       Assn.block (pStateOut + P + k * Q) ((P - k) * Q),
       Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A),
       Assn.block pScr (witEvalScrWords ℓ)]⟩ : SInv))
    (fun st => P - st.1)
    from (0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < P := by wr_omega
    have hstep_cost : ((P - k : ℕ) : ℤ) * ((witOnePiCost ℓ Q + 120 : ℕ) : ℤ) -
        ((P - (k + 1) : ℕ) : ℤ) * ((witOnePiCost ℓ Q + 120 : ℕ) : ℤ) =
        ((witOnePiCost ℓ Q + 120 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by wr_omega), Nat.cast_sub (by wr_omega)]; push_cast; ring
    have hkQ_lt : k * Q < P * Q := Nat.mul_lt_mul_of_pos_right hk_lt hQ_pos
    have hpOB_ws : pStateOut + k < 2 ^ ws := by wr_omega
    have hpOP_ws : pStateOut + P < 2 ^ ws := by wr_omega
    have hpOW_ws : pStateOut + P + k * Q < 2 ^ ws := by wr_omega
    have hsplit_b : Assn.block (pStateOut + k) (P - k) =
        Assn.block (pStateOut + k) 1 * Assn.block (pStateOut + (k + 1)) (P - (k + 1)) := by
      conv_rhs => rw [show pStateOut + (k + 1) = pStateOut + k + 1 by wr_omega, ← Assn.block_add]
      congr 1; wr_omega
    have hsplit_w : Assn.block (pStateOut + P + k * Q) ((P - k) * Q) =
        Assn.block (pStateOut + P + k * Q) Q * Assn.block (pStateOut + P + (k + 1) * Q) ((P - (k + 1)) * Q) := by
      have h1' : (P - k) * Q = Q + (P - (k + 1)) * Q := by
        have : P - k = 1 + (P - (k + 1)) := by wr_omega
        rw [this, Nat.add_mul, one_mul]
      have h2' : pStateOut + P + k * Q + Q = pStateOut + P + (k + 1) * Q := by ring
      rw [h1', Assn.block_add, h2']
    sep_apply hsplit_b; sep_apply hsplit_w
    sep_step -- pOB
    sep_step -- pOW
    (try subst pOB); (try subst pOW)
    sep_step from ({ d with idx := k } : WitEvalOnePiIn ℓ numColors)
    have hres_eq : witOrderedResult { d with idx := k } = qOut := rfl
    rw [hres_eq]
    have hbase_succ : Assn.list pStateOut (baseOut.take k) *
        ((pStateOut + k) ↦ (qOut.base (hornerDecodeLocalCol ℓ k)).1) =
        Assn.list pStateOut (baseOut.take (k + 1)) := by
      have hk_b : k < baseOut.length := by rw [hbase_len]; exact hk_lt
      have htk : baseOut.take (k + 1) = baseOut.take k ++ [baseOut[k]'hk_b] :=
        List.take_succ_eq_append_getElem hk_b
      have hget : baseOut[k]'hk_b = (qOut.base (hornerDecodeLocalCol ℓ k)).1 := by
        simp [baseOut, hornerLocalCols]
      rw [htk, hget, Assn.list_append, List.length_take, hbase_len, Nat.min_eq_left (le_of_lt hk_lt),
        Assn.list_cons, Assn.list_nil, mul_one]
    have hwit_succ : Assn.list (pStateOut + P) (witFlat.take (k * Q)) *
        Assn.list (pStateOut + P + k * Q)
          ((List.finRange Q).map fun s => encodeOptWit d.n (qOut.wit (hornerDecodeLocalCol ℓ k) s)) =
        Assn.list (pStateOut + P) (witFlat.take ((k + 1) * Q)) := by
      rw [witFlat_take_step qOut hk_lt, Assn.list_append, List.length_take, hwit_len,
        Nat.min_eq_left (le_of_lt hkQ_lt)]
    sep_apply hbase_succ
    sep_apply hwit_succ
    sep_step -- idx := idx + 1
    push_cast at hstep_cost ⊢; wr_linarith
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = P := by wr_omega
    subst hk_eq
    sep_apply (show Assn.block (pStateOut + P) (P - P) = 1 by rw [Nat.sub_self]; exact Assn.block_zero _)
    sep_apply (show Assn.block (pStateOut + P + P * Q) ((P - P) * Q) = 1 by
      rw [Nat.sub_self, Nat.zero_mul]; exact Assn.block_zero _)
    sep_apply (show Assn.list pStateOut (baseOut.take P) * Assn.list (pStateOut + P) (witFlat.take (P * Q)) =
        Assn.list pStateOut (encodeWitState ℓ d.n Q qOut) by
      rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega)]
      exact (encodeWitState_split_assn pStateOut ℓ d.n Q qOut).symm)
    sep_step -- return 0
  · dsimp only [P, Q]; push_cast; wr_linarith

/-- Top-level witness automaton transition evaluator matching `tdAutEvalSpec`:
symmetrically orders `(Y, qy)` and `(Z, qz)` via `childLtP` when `arity = 2`, then invokes
`loopP` (`witEvalLoop`) across all `P = (ℓ + 1)^(ℓ + 1)` local colourings. -/
wram_def witEval (childLtP loopP : ℕ)
    (arity, pBagX, lenB, pEdgesX, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     pStateY, pStateZ, pStateOut, pCtx, pScr) {
  n := mem[pCtx + 1]
  Q := mem[pCtx + 3]
  P := mem[pCtx + 5]
  pAdh1 := pAdhY
  k1 := kY
  pState1 := pStateY
  pAdh2 := pAdhZ
  k2 := kZ
  pState2 := pStateZ
  if arity == 2 {
    sw := childLtP(pAdhZ, kZ, pStateZ, pAdhY, kY, pStateY, P, Q, n)
    if sw == 1 {
      pAdh1 := pAdhZ
      k1 := kZ
      pState1 := pStateZ
      pAdh2 := pAdhY
      k2 := kY
      pState2 := pStateY
    }
  }
  _r := loopP(arity, pBagX, lenB, pEdgesX, pAdhX, kX, pAdh1, k1, pAdh2, k2,
              pState1, pState2, pStateOut, pCtx, pScr, P, Q)
  return 0
}

set_option maxHeartbeats 1200000 in
theorem witEval_meets {ws ℓ₀ numColors n : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {prog : Program} {f childLtP loopP : ℕ}
    (hp_proc : prog.procs[f]? = some (witEval childLtP loopP))
    (hclt : Meets ws prog childLtP ((witChildLtSpec ws).withCost fun d _ =>
      80 * d.Z.card + 80 * localColCount d.ℓ + 100 * (localColCount d.ℓ * d.Q) + 120))
    (hloop : Meets ws prog loopP ((witEvalLoopSpec ws ℓ₀ numColors).withCost fun d _ =>
      localColCount ℓ₀ * (witOnePiCost ℓ₀ d.A.numStates + 120) + 80)) :
    Meets ws prog f ((tdAutEvalSpec ws (witAutFamily ℓ₀ numColors vcol A)
      (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
      (witExtraPre ℓ₀ n numColors A ws)).withCost fun _ _ => witEvalCost ℓ₀ A.numStates) := by
  sep_enter d with har_le hcan hBcard hXsub hYsub hZsub hsy hsz hctx hextra
  rcases hctx with ⟨hell_eq, hctx_eq⟩
  rcases hextra with ⟨hS_eq, hscr_eq, hV_lt, hws⟩
  rw [hell_eq, hctx_eq, hS_eq, hscr_eq]
  rw [hell_eq] at hBcard hsy hsz
  rw [hS_eq] at hsy hsz hws
  let B := ℓ₀ + 1
  let Q := A.numStates
  let P := localColCount ℓ₀
  let S := P * (1 + Q)
  let σ := treeAlphabetSize ℓ₀ (2 ^ numColors) 1
  sep_words
  have hQ_pos : 0 < Q := Fin.pos A.init
  have hB_pos : 0 < B := Nat.succ_pos ℓ₀
  have hP_pos : 0 < P := Nat.pow_pos hB_pos
  have hP_le_S : P ≤ S := Nat.le_mul_of_pos_right P (by wr_omega)
  have hctx_len : (witCtxList ℓ₀ n numColors vcol A).length = 8 + n + σ * 2 * Q * Q := by
    simp [witCtxList, encodeWitDelta_length, σ, Q]; wr_omega
  have hpCtx_end : pCtx + (8 + n + σ * 2 * Q * Q) ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_apply (witCtxList_split_assn pCtx ℓ₀ n numColors vcol A)
  sep_step -- n
  sep_step -- Q
  sep_step -- P
  (try subst n_1); (try subst Q_1); (try subst P_1)
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  sep_step -- pAdh1 := pAdhY
  sep_step -- k1 := kY
  sep_step -- pState1 := pStateY
  sep_step -- pAdh2 := pAdhZ
  sep_step -- k2 := kZ
  sep_step -- pState2 := pStateZ
  sep_apply (witCtxList_split_assn pCtx ℓ₀ n numColors vcol A).symm
  let qOut : WitnessStateOf ℓ₀ Q := tdAutEvalResult (witAutFamily ℓ₀ numColors vcol A) d
  have hcost_le : P * (witOnePiCost ℓ₀ Q + 120) + 80 + (80 * B + 80 * P + 100 * (P * Q) + 120) + 200 ≤
      witEvalCost ℓ₀ Q := by
    unfold witEvalCost; dsimp only [P, Q, B]
    have h1' : localColCount ℓ₀ * (witOnePiCost ℓ₀ A.numStates + 120) + 80 * localColCount ℓ₀ =
        localColCount ℓ₀ * (witOnePiCost ℓ₀ A.numStates + 200) := by ring
    wr_linarith
  have hcost_Z : ((P * (witOnePiCost ℓ₀ Q + 120) + 80 + (80 * B + 80 * P + 100 * (P * Q) + 120) + 200 : ℕ) : ℤ) ≤
      (witEvalCost ℓ₀ Q : ℤ) := by exact_mod_cast hcost_le
  sep_step -- if arity == 2
  · have har2 : d.arity = 2 := hcond
    have hsy_eq : d.sy = encodeWitState ℓ₀ n Q d.qy := (hsy (by wr_omega)).2.1
    have hsz_eq : d.sz = encodeWitState ℓ₀ n Q d.qz := (hsz har2).2.1
    have hqy_lt : ∀ π t a, d.qy.wit π t = some a → a < n := (hsy (by wr_omega)).2.2
    have hqz_lt : ∀ π t a, d.qz.wit π t = some a → a < n := (hsz har2).2.2
    have hZcard : d.Z_adh.card ≤ B := le_trans (Finset.card_le_card hZsub) hBcard
    have hYcard : d.Y_adh.card ≤ B := le_trans (Finset.card_le_card hYsub) hBcard
    have hclt_ws : d.Z_adh.card + d.Y_adh.card + localColCount ℓ₀ * (1 + Q) + n + 16 < 2 ^ ws := by
      have hscr_ge : 8 * B ≤ witEvalScrWords ℓ₀ := by unfold witEvalScrWords; dsimp only [B]; wr_omega
      dsimp only [B, S, P, Q] at hZcard hYcard hws hscr_ge ⊢; wr_omega
    sep_apply (show (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) =
        Assn.list pStateY (encodeWitState ℓ₀ n Q d.qy) by simp [har2, hsy_eq])
    sep_apply (show (if d.arity = 2 then Assn.list pStateZ d.sz else 1) =
        Assn.list pStateZ (encodeWitState ℓ₀ n Q d.qz) by simp [har2, hsz_eq])
    sep_step -- seq_assoc
    sep_step from (⟨ℓ₀, n, Q, d.Z_adh, d.Y_adh, d.qz, d.qy⟩ : WitChildLtIn)
    sep_step -- if sw == 1
    · have hsw_true : hornerChildLt (d.Z_adh, d.qz) (d.Y_adh, d.qy) = true := by
        rw [hsw] at hcond_1
        cases h : hornerChildLt (d.Z_adh, d.qz) (d.Y_adh, d.qy)
        · simp [h] at hcond_1
        · rfl
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      let din : WitEvalOnePiIn ℓ₀ numColors :=
        ⟨n, vcol, A, d.arity, d.HB, d.X, d.Z_adh, d.Y_adh, d.qz, d.qy, 0⟩
      have hdin_q1 : din.arity ≥ 1 → ∀ π t a, din.q₁.wit π t = some a → a < din.n := fun _ => hqz_lt
      have hdin_q2 : din.arity = 2 → ∀ π t a, din.q₂.wit π t = some a → a < din.n := fun _ => hqy_lt
      have hres : witOrderedResult din = qOut := by
        unfold witOrderedResult din qOut tdAutEvalResult witAutFamily hornerWitnessAutomatonOf
        simp [har2, hsw_true]
      have hqOut_lt : ∀ π t a, qOut.wit π t = some a → a < n := by
        rw [← hres]; unfold witOrderedResult din; simp only [har2, show (2 : ℕ) ≠ 0 by wr_omega,
          show (2 : ℕ) ≠ 1 by wr_omega, ↓reduceIte]
        exact witnessTransOrderedOf_wit_lt A hV_lt hqz_lt (fun q₂ h => by cases Option.some.inj h; exact hqy_lt)
      sep_apply (show Assn.list pStateZ (encodeWitState ℓ₀ n Q d.qz) =
          (if din.arity ≥ 1 then Assn.list pStateZ (encodeWitState ℓ₀ n Q din.q₁) else 1) by simp [din, har2])
      sep_apply (show Assn.list pStateY (encodeWitState ℓ₀ n Q d.qy) =
          (if din.arity = 2 then Assn.list pStateY (encodeWitState ℓ₀ n Q din.q₂) else 1) by simp [din, har2])
      sep_step from din
      rw [hres]
      sep_apply (show Assn.list pEdgesX (encodeClAdj (ℓ₀ + 1) din.HB) =
          Assn.list pEdgesX (encodeClAdj (d.ell + 1) d.HB) by simp [din, hell_eq])
      sep_apply (show Assn.list pCtx (witCtxList ℓ₀ din.n numColors din.vcol din.A) =
          Assn.list pCtx d.ctx by simp [din, hctx_eq])
      sep_apply (show Assn.block pScr (witEvalScrWords ℓ₀) =
          Assn.block pScr d.scrWords by rw [hscr_eq])
      sep_apply (show (if din.arity ≥ 1 then Assn.list pStateZ (encodeWitState ℓ₀ n Q din.q₁) else 1) =
          (if d.arity = 2 then Assn.list pStateZ d.sz else 1) by simp [din, har2, hsz_eq])
      sep_apply (show (if din.arity = 2 then Assn.list pStateY (encodeWitState ℓ₀ n Q din.q₂) else 1) =
          (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) by simp [din, har2, hsy_eq])
      have hlen_out : (encodeWitState ℓ₀ din.n din.A.numStates qOut).length = d.S := by
        rw [hS_eq]; exact encodeWitState_length ℓ₀ n Q qOut
      have hrep_out : witStateRepFamily ℓ₀ n A.numStates d.ell d.X
          (tdAutEvalResult (witAutFamily ℓ₀ numColors vcol A) d)
          (encodeWitState ℓ₀ din.n din.A.numStates qOut) := by
        rw [hell_eq]; exact ⟨rfl, hqOut_lt⟩
      sep_step -- return 0
      have hZ_Z : ((80 * d.Z_adh.card : ℕ) : ℤ) ≤ ((80 * B : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left 80 hZcard
      have hPQ_nn : (0 : ℤ) ≤ ↑(localColCount ℓ₀) * ↑A.numStates := by positivity
      dsimp only [din, P, Q, B] at hcost_Z hZ_Z ⊢; push_cast at hcost_Z hZ_Z ⊢; wr_linarith
    · have hsw_false : hornerChildLt (d.Z_adh, d.qz) (d.Y_adh, d.qy) = false := by
        rw [hsw] at hcond_1
        cases h : hornerChildLt (d.Z_adh, d.qz) (d.Y_adh, d.qy)
        · rfl
        · simp [h] at hcond_1
      sep_step -- skip
      let din : WitEvalOnePiIn ℓ₀ numColors :=
        ⟨n, vcol, A, d.arity, d.HB, d.X, d.Y_adh, d.Z_adh, d.qy, d.qz, 0⟩
      have hdin_q1 : din.arity ≥ 1 → ∀ π t a, din.q₁.wit π t = some a → a < din.n := fun _ => hqy_lt
      have hdin_q2 : din.arity = 2 → ∀ π t a, din.q₂.wit π t = some a → a < din.n := fun _ => hqz_lt
      have hres : witOrderedResult din = qOut := by
        unfold witOrderedResult din qOut tdAutEvalResult witAutFamily hornerWitnessAutomatonOf
        simp [har2, hsw_false]
      have hqOut_lt : ∀ π t a, qOut.wit π t = some a → a < n := by
        rw [← hres]; unfold witOrderedResult din; simp only [har2, show (2 : ℕ) ≠ 0 by wr_omega,
          show (2 : ℕ) ≠ 1 by wr_omega, ↓reduceIte]
        exact witnessTransOrderedOf_wit_lt A hV_lt hqy_lt (fun q₂ h => by cases Option.some.inj h; exact hqz_lt)
      sep_apply (show Assn.list pStateY (encodeWitState ℓ₀ n Q d.qy) =
          (if din.arity ≥ 1 then Assn.list pStateY (encodeWitState ℓ₀ n Q din.q₁) else 1) by simp [din, har2])
      sep_apply (show Assn.list pStateZ (encodeWitState ℓ₀ n Q d.qz) =
          (if din.arity = 2 then Assn.list pStateZ (encodeWitState ℓ₀ n Q din.q₂) else 1) by simp [din, har2])
      sep_step from din
      rw [hres]
      sep_apply (show Assn.list pEdgesX (encodeClAdj (ℓ₀ + 1) din.HB) =
          Assn.list pEdgesX (encodeClAdj (d.ell + 1) d.HB) by simp [din, hell_eq])
      sep_apply (show Assn.list pCtx (witCtxList ℓ₀ din.n numColors din.vcol din.A) =
          Assn.list pCtx d.ctx by simp [din, hctx_eq])
      sep_apply (show Assn.block pScr (witEvalScrWords ℓ₀) =
          Assn.block pScr d.scrWords by rw [hscr_eq])
      sep_apply (show (if din.arity ≥ 1 then Assn.list pStateY (encodeWitState ℓ₀ n Q din.q₁) else 1) =
          (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) by simp [din, har2, hsy_eq])
      sep_apply (show (if din.arity = 2 then Assn.list pStateZ (encodeWitState ℓ₀ n Q din.q₂) else 1) =
          (if d.arity = 2 then Assn.list pStateZ d.sz else 1) by simp [din, har2, hsz_eq])
      have hlen_out : (encodeWitState ℓ₀ din.n din.A.numStates qOut).length = d.S := by
        rw [hS_eq]; exact encodeWitState_length ℓ₀ n Q qOut
      have hrep_out : witStateRepFamily ℓ₀ n A.numStates d.ell d.X
          (tdAutEvalResult (witAutFamily ℓ₀ numColors vcol A) d)
          (encodeWitState ℓ₀ din.n din.A.numStates qOut) := by
        rw [hell_eq]; exact ⟨rfl, hqOut_lt⟩
      sep_step -- return 0
      have hZ_Z : ((80 * d.Z_adh.card : ℕ) : ℤ) ≤ ((80 * B : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left 80 hZcard
      have hPQ_nn : (0 : ℤ) ≤ ↑(localColCount ℓ₀) * ↑A.numStates := by positivity
      dsimp only [din, P, Q, B] at hcost_Z hZ_Z ⊢; push_cast at hcost_Z hZ_Z ⊢; wr_linarith
  · have har_ne2 : d.arity ≠ 2 := hcond
    sep_step -- skip
    let din : WitEvalOnePiIn ℓ₀ numColors :=
      ⟨n, vcol, A, d.arity, d.HB, d.X, d.Y_adh, d.Z_adh, d.qy, d.qz, 0⟩
    have hres : witOrderedResult din = qOut := by
      unfold witOrderedResult din qOut tdAutEvalResult witAutFamily hornerWitnessAutomatonOf
      by_cases h0 : d.arity = 0
      · simp [h0]
      · have h1' : d.arity = 1 := by wr_omega
        simp [h1']
    have hqOut_lt : ∀ π t a, qOut.wit π t = some a → a < n := by
      rw [← hres]; unfold witOrderedResult din
      by_cases h0 : d.arity = 0
      · simp only [h0, ↓reduceIte]; exact witnessInitOf_wit_lt A (fun v hv => hV_lt v hv)
      · have h1' : d.arity = 1 := by wr_omega
        simp only [h1', show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte]
        exact witnessTransOrderedOf_wit_lt A hV_lt (hsy (by wr_omega)).2.2 (fun _ h => by cases h)
    have hsy_if : (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) =
        (if din.arity ≥ 1 then Assn.list pStateY (encodeWitState ℓ₀ n Q din.q₁) else 1) := by
      dsimp only [din]; split_ifs with h1'
      · rw [(hsy h1').2.1]
      · rfl
    have hsz_if : (if d.arity = 2 then Assn.list pStateZ d.sz else 1) =
        (if din.arity = 2 then Assn.list pStateZ (encodeWitState ℓ₀ n Q din.q₂) else 1) := by
      simp [din, har_ne2]
    have hdin_q1 : din.arity ≥ 1 → ∀ π t a, din.q₁.wit π t = some a → a < din.n :=
      fun h1' => (hsy h1').2.2
    have hdin_q2 : din.arity = 2 → ∀ π t a, din.q₂.wit π t = some a → a < din.n :=
      fun h2' => absurd h2' har_ne2
    sep_apply hsy_if
    sep_apply hsz_if
    sep_step from din
    rw [hres]
    sep_apply (show Assn.list pEdgesX (encodeClAdj (ℓ₀ + 1) din.HB) =
        Assn.list pEdgesX (encodeClAdj (d.ell + 1) d.HB) by simp [din, hell_eq])
    sep_apply (show Assn.list pCtx (witCtxList ℓ₀ din.n numColors din.vcol din.A) =
        Assn.list pCtx d.ctx by simp [din, hctx_eq])
    sep_apply (show Assn.block pScr (witEvalScrWords ℓ₀) =
        Assn.block pScr d.scrWords by rw [hscr_eq])
    sep_apply hsy_if.symm
    sep_apply hsz_if.symm
    have hlen_out : (encodeWitState ℓ₀ din.n din.A.numStates qOut).length = d.S := by
      rw [hS_eq]; exact encodeWitState_length ℓ₀ n Q qOut
    have hrep_out : witStateRepFamily ℓ₀ n A.numStates d.ell d.X
        (tdAutEvalResult (witAutFamily ℓ₀ numColors vcol A) d)
        (encodeWitState ℓ₀ din.n din.A.numStates qOut) := by
      rw [hell_eq]; exact ⟨rfl, hqOut_lt⟩
    sep_step -- return 0
    have hPQ_nn : (0 : ℤ) ≤ ↑(localColCount ℓ₀) * ↑A.numStates := by positivity
    dsimp only [din, P, Q, B] at hcost_Z ⊢; push_cast at hcost_Z ⊢; wr_linarith

/-- Complete deterministic Word-RAM module for the witness automaton transition evaluator
(depends on `witEncodeLocalCol`, `witRunChain`, `witMinUpdate` from `witnessAutMod`). -/
def witnessEvalMod : Module String :=
  ⟨[
    ("witDecodePi", fun _ => witDecodePi),
    ("witIdxInSorted", fun _ => witIdxInSorted),
    ("witChildLt", fun _ => witChildLt),
    ("witExtendCol", fun i => witExtendCol (i "witIdxInSorted")),
    ("witRestrictEncode", fun i => witRestrictEncode (i "witIdxInSorted") (i "witEncodeLocalCol")),
    ("witBagCode", fun _ => witBagCode),
    ("witFillBorn", fun _ => witFillBorn),
    ("witFillEdges", fun _ => witFillEdges),
    ("witUpdateBorn", fun i => witUpdateBorn (i "witRunChain") (i "witMinUpdate")),
    ("witUpdateChild1", fun i => witUpdateChild1 (i "witMinUpdate")),
    ("witUpdateChild2", fun i => witUpdateChild2 (i "witMinUpdate")),
    ("witFillConst", fun _ => witFillConst),
    ("witPrepLocal", fun i => witPrepLocal (i "witDecodePi") (i "witExtendCol") (i "witBagCode")
      (i "witFillBorn") (i "witFillEdges") (i "witRunChain")),
    ("witEvalOnePi0", fun i => witEvalOnePi0 (i "witUpdateBorn")),
    ("witEvalOnePi1", fun i => witEvalOnePi1 (i "witRestrictEncode") (i "witUpdateBorn")
      (i "witUpdateChild1")),
    ("witEvalOnePi2Rows", fun i => witEvalOnePi2Rows (i "witUpdateBorn")
      (i "witUpdateChild1") (i "witUpdateChild2")),
    ("witEvalOnePi2", fun i => witEvalOnePi2 (i "witRestrictEncode") (i "witEvalOnePi2Rows")),
    ("witEvalOnePi", fun i => witEvalOnePi (i "witPrepLocal") (i "witFillConst")
      (i "witEvalOnePi0") (i "witEvalOnePi1") (i "witEvalOnePi2")),
    ("witEvalLoop", fun i => witEvalLoop (i "witEvalOnePi")),
    ("witEval", fun i => witEval (i "witChildLt") (i "witEvalLoop"))
  ]⟩

theorem witnessEvalMod_noRand : witnessEvalMod.NoRand := by
  wram_no_rand

/-- Uniform-constant verification of `"witEval"` in `witnessEvalMod` (constant `1`). -/
theorem witEval_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : witnessAutMod.Placed prog idx) (he : witnessEvalMod.Placed prog idx)
    (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    Meets ws prog (idx "witEval")
      ((tdAutEvalSpec ws (witAutFamily ℓ₀ numColors vcol A)
        (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
        (witExtraPre ℓ₀ n numColors A ws)).withCost fun _ _ =>
        1 * witEvalCost ℓ₀ A.numStates) := by
  have hrun := witRunChain_meets (ws := ws) (ha "witRunChain" (fun _ => witRunChain) (by first | mem_step | simp [witnessAutMod]))
  have hmin := witMinUpdate_meets (ws := ws) (ha "witMinUpdate" (fun _ => witMinUpdate) (by first | mem_step | simp [witnessAutMod]))
  have henc := witEncodeLocalCol_meets (ws := ws) (ha "witEncodeLocalCol" (fun _ => witEncodeLocalCol) (by first | mem_step | simp [witnessAutMod]))
  have hdec := witDecodePi_meets (ws := ws) (he "witDecodePi" (fun _ => witDecodePi) (by first | mem_step | simp [witnessEvalMod]))
  have hidx := witIdxInSorted_meets (ws := ws) (he "witIdxInSorted" (fun _ => witIdxInSorted) (by first | mem_step | simp [witnessEvalMod]))
  have hclt := witChildLt_meets (ws := ws) (he "witChildLt" (fun _ => witChildLt) (by first | mem_step | simp [witnessEvalMod]))
  have hext := witExtendCol_meets (ws := ws)
    (he "witExtendCol" (fun i => witExtendCol (i "witIdxInSorted")) (by first | mem_step | simp [witnessEvalMod])) hidx
  have hrest := witRestrictEncode_meets (ws := ws)
    (he "witRestrictEncode" (fun i => witRestrictEncode (i "witIdxInSorted") (i "witEncodeLocalCol")) (by first | mem_step | simp [witnessEvalMod]))
    hidx henc
  have hbag := witBagCode_meets (ws := ws) (he "witBagCode" (fun _ => witBagCode) (by first | mem_step | simp [witnessEvalMod]))
  have hborn := witFillBorn_meets (ws := ws) (he "witFillBorn" (fun _ => witFillBorn) (by first | mem_step | simp [witnessEvalMod]))
  have hedg := witFillEdges_meets (ws := ws) (he "witFillEdges" (fun _ => witFillEdges) (by first | mem_step | simp [witnessEvalMod]))
  have hub := witUpdateBorn_meets (ws := ws)
    (he "witUpdateBorn" (fun i => witUpdateBorn (i "witRunChain") (i "witMinUpdate")) (by first | mem_step | simp [witnessEvalMod]))
    hrun hmin
  have huc1 := witUpdateChild1_meets (ws := ws)
    (he "witUpdateChild1" (fun i => witUpdateChild1 (i "witMinUpdate")) (by first | mem_step | simp [witnessEvalMod])) hmin
  have huc2 := witUpdateChild1_meets (ws := ws)
    (he "witUpdateChild2" (fun i => witUpdateChild2 (i "witMinUpdate")) (by first | mem_step | simp [witnessEvalMod])) hmin
  have hfc := witFillConst_meets (ws := ws) (he "witFillConst" (fun _ => witFillConst) (by first | mem_step | simp [witnessEvalMod]))
  have hprep := witPrepLocal_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witPrepLocal" (fun i => witPrepLocal (i "witDecodePi") (i "witExtendCol") (i "witBagCode")
      (i "witFillBorn") (i "witFillEdges") (i "witRunChain")) (by first | mem_step | simp [witnessEvalMod]))
    hdec hext hbag hborn hedg hrun
  have hpi0 := witEvalOnePi0_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi0" (fun i => witEvalOnePi0 (i "witUpdateBorn")) (by first | mem_step | simp [witnessEvalMod])) hub
  have hpi1 := witEvalOnePi1_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi1" (fun i => witEvalOnePi1 (i "witRestrictEncode") (i "witUpdateBorn")
      (i "witUpdateChild1")) (by first | mem_step | simp [witnessEvalMod])) hrest hub huc1
  have hpi2r := witEvalOnePi2Rows_meets (ws := ws)
    (he "witEvalOnePi2Rows" (fun i => witEvalOnePi2Rows (i "witUpdateBorn")
      (i "witUpdateChild1") (i "witUpdateChild2")) (by first | mem_step | simp [witnessEvalMod])) hub huc1 huc2
  have hpi2 := witEvalOnePi2_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi2" (fun i => witEvalOnePi2 (i "witRestrictEncode") (i "witEvalOnePi2Rows"))
      (by first | mem_step | simp [witnessEvalMod])) hrest hpi2r
  have hone := witEvalOnePi_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi" (fun i => witEvalOnePi (i "witPrepLocal") (i "witFillConst")
      (i "witEvalOnePi0") (i "witEvalOnePi1") (i "witEvalOnePi2")) (by first | mem_step | simp [witnessEvalMod]))
    hprep hfc hpi0 hpi1 hpi2
  have hlp := witEvalLoop_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalLoop" (fun i => witEvalLoop (i "witEvalOnePi")) (by first | mem_step | simp [witnessEvalMod])) hone
  have hev := witEval_meets (ws := ws) (ℓ₀ := ℓ₀) (numColors := numColors) (n := n) (vcol := vcol) A
    (he "witEval" (fun i => witEval (i "witChildLt") (i "witEvalLoop")) (by first | mem_step | simp [witnessEvalMod]))
    hclt hlp
  exact hev.withCost_mono fun _ _ => by simp

/-- Linking theorem: given `witnessAutMod` and `witnessEvalMod` placed in `prog`, `witEval`
meets `tdAutEvalSpec` for `hornerWitnessAutomatonOf ℓ₀ numColors vcol A` in
`O(witEvalCost ℓ₀ Q)` time with one program-independent constant (`1`). -/
theorem witnessEvalMod_meetsO :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      witnessAutMod.Placed prog idx →
      witnessEvalMod.Placed prog idx →
      ∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
        (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
        Meets ws prog (idx "witEval")
          ((tdAutEvalSpec ws (witAutFamily ℓ₀ numColors vcol A)
            (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
            (witExtraPre ℓ₀ n numColors A ws)).withCost fun _ _ =>
              K * witEvalCost ℓ₀ A.numStates) :=
  ⟨1, fun ha he ℓ₀ numColors n vcol A => witEval_meets_unif ha he ℓ₀ numColors n vcol A⟩

end WramWitEval

end MinorDecomp.Dyn
