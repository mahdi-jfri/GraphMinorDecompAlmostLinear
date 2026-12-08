module

public import MinorDecomp.Dyn.WramShrinkPhase1
public import MinorDecomp.Dyn.WramShrinkPhase2

import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Shrinking Driver Specification (`dynShrink`, `dynShrinkSpec`, `[Dyn2023, Lemma 3.9]`)

Defines the top-level deterministic Word-RAM shrinking driver `dynShrink`
(`args = [pActiveHdr, pScr]`), its input structure `DynShrinkIn`, its separation-logic
specification `dynShrinkSpec`, and the arithmetic word-size and credit-bound helper lemmas
(`dynShrink_word_bounds`, `dynShrink_credit_bound`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-- Top-level deterministic dynamic treewidth shrinking driver (`args = [pActiveHdr, pScr]`,
`[Dyn2023, Lemma 3.9]`):
1. Runs Phase 1 (`dynShrinkPhase1`): extract graph, `tdLeanToShallow` at width `k`, install into
   slots `0..ms-1`, update `(mLive, root, nFree)` in `DynHdr`.
2. Runs Phase 2a (`dynShrinkPhase2a`): BFS orders, depths, `top`, edge placement.
3. Runs Phase 2b (`dynShrinkPhase2b`): bottom-up closure and witness automaton rebuild.
4. Zeroes the first `dynScrZeroWords h = 2 * (n + cap)` words of `pScr` (`fill`), so that the
   zero prefix of the scratch arena holds on exit. -/
wram_def dynShrink (phase1P phase2aP phase2bP fillP : ℕ) (pActiveHdr, pScr) {
  n := mem[pActiveHdr]
  k := mem[pActiveHdr + 1]
  cap := mem[pActiveHdr + 6]
  M := mem[pActiveHdr + 35]
  capPairs := k * n + 1
  bBud := M * (n + 1)
  b0 := 3 * k + 3
  ln1 := 8 + (bBud + (3 * bBud) * (b0 + 4) + 8) + (12 * bBud + 16)
  ln2 := (2 * bBud) * (14 + 7 * b0) + 6 * b0 + 32
  leanNeed := 8 + ln1 + ln2
  pTopOrd := pScr + 2 + 2 * capPairs + 9 + leanNeed
  pBotOrd := pTopOrd + cap
  pAutScr := pBotOrd + cap
  mG := phase1P(pActiveHdr, pScr)
  _r1 := phase2aP(pActiveHdr, pScr, mG, pTopOrd)
  _r2 := phase2bP(pActiveHdr, pBotOrd, pAutScr)
  _r3 := fillP(pScr, 2 * (n + cap), 0)
  return 0
}

/-- Named input bundle for `dynShrinkSpec`. -/
structure DynShrinkIn where
  numColors : ℕ
  m : ℕ
  M : ℕ
  k : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  D : AnnotatedTD (Fin m)
  hdr : DynHdr

/-- **Specification of `dynShrink`** (`args = [pActiveHdr, pScr]`):
* **Precondition:** `DynTDCoreValid M k φ hdr a s D nid` (without requiring `m < shrinkT` or
  `height < heightL`, so callers such as `dynAddEdge` and `dynImproveHeight` may invoke `dynShrink`
  whenever the thresholds are exceeded), `s.HasTreewidthAtMost k`, `C (k + 2) + C' * (k + 1) ≤ M`,
  and linear word-size headroom (`dynShrinkWordBound`); heap owns `DynTDCoreHeap pActiveHdr hdr a s φ`
  together with the zero prefix `pScr[0 .. dynScrZeroWords hdr)` and scratch tail
  `dynShrinkScrWords M k s.n - dynScrZeroWords hdr`.
* **Postcondition:** returns `0`; produces `h'` (`h'.FixedEq hdr`), `a'`, `ms`, and
  `D' : AnnotatedTD (Fin ms)` satisfying `DynTDCoreValid M k φ h' a' s D' Fin.val`,
  `ms < leanShrinkThreshLin M k s.n`, `D'.tree.height D'.tree.root < leanHeightLimitLin M k s.n`,
  and `2 * tdPotential (leanDynWidth k) D'.toRootedTD ≤ leanShrinkThreshLin M k s.n`, owning
  `DynTDCoreHeap pActiveHdr h' a' s φ` and restoring the zero prefix
  `Assn.list pScr (List.replicate (dynScrZeroWords h') 0)` and scratch tail.
* **Cost:** `O_{M, k, numColors, |φ|}(n + 1)` (`(d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ`). -/
noncomputable def dynShrinkSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec DynShrinkIn where
  pre := fun d args =>
    ⨆ (pActiveHdr : ℕ) (pScr : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      ⌜args = [pActiveHdr, pScr] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
        d.s.HasTreewidthAtMost d.k ∧
        C (d.k + 2) + C' * (d.k + 1) ≤ d.M ∧
        pActiveHdr + 36 < 2 ^ ws ∧
        pScr + dynShrinkScrWords d.M d.k d.s.n + 256 < 2 ^ ws ∧
        dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws⌝ *
      DynTDCoreHeap pActiveHdr d.hdr a d.s d.φ *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (dynShrinkScrWords d.M d.k d.s.n - dynScrZeroWords d.hdr)
  post := fun d args r =>
    ⨆ (pActiveHdr : ℕ) (pScr : ℕ) (h' : DynHdr) (a' : DynTDArrays)
      (ms : ℕ) (D' : AnnotatedTD (Fin ms)),
      ⌜args = [pActiveHdr, pScr] ∧ r = 0 ∧
        h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' d.s D' Fin.val ∧
        ms < leanShrinkThreshLin d.M d.k d.s.n ∧
        D'.tree.height D'.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        2 * tdPotential (leanDynWidth d.k) D'.toRootedTD ≤ leanShrinkThreshLin d.M d.k d.s.n⌝ *
      DynTDCoreHeap pActiveHdr h' a' d.s d.φ *
      Assn.list pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (pScr + dynScrZeroWords h') (dynShrinkScrWords d.M d.k d.s.n - dynScrZeroWords h')

/-- Word-size arithmetic bounds for the top-level `dynShrink` straight-line arithmetic and scratch
sub-regions. -/
lemma dynShrink_word_bounds {ws M k numColors n cap pScr : ℕ} {φ : MSO2Formula numColors}
    (hM1 : 1 ≤ M) (hcap : cap = dynCap M k n)
    (hpScr : pScr + dynShrinkScrWords M k n + 256 < 2 ^ ws)
    (hwb : dynShrinkWordBound M k numColors φ n < 2 ^ ws) :
    let capPairs := k * n + 1
    let bBud := M * (n + 1)
    let b0 := 3 * k + 3
    let ln := 8 + (8 + (bBud + (3 * bBud) * (b0 + 4) + 8) + (12 * bBud + 16)) +
      ((2 * bBud) * (14 + 7 * b0) + 6 * b0 + 32)
    (2 * capPairs < 2 ^ ws ∧ 3 * bBud < 2 ^ ws ∧ 14 + 7 * b0 < 2 ^ ws ∧
      ln < 2 ^ ws ∧ pScr + ((2 + 2 * capPairs) + 9 + dynShrinkLeanNeed M k n) + 2 * cap < 2 ^ ws ∧
      2 * (n + cap) < 2 ^ ws) ∧
    (2 * (n + cap) ≤ dynShrinkScrWords M k n) := by
  dsimp only
  subst hcap
  have hsub := dynShrinkLeanNeed_subbounds M k n
  have hscr_le : (2 + 2 * (k * n + 1)) + 9 + dynShrinkLeanNeed M k n +
      2 * dynCap M k n ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords; dsimp only; wr_omega
  have hscr_wb : dynShrinkScrWords M k n + 512 ≤ dynShrinkWordBound M k numColors φ n := by
    unfold dynShrinkWordBound; dsimp only; wr_omega
  have hz_le : 2 * (n + dynCap M k n) ≤ dynShrinkScrWords M k n :=
    dynScrZeroWords_le_shrinkScr hM1
  have h14_le : 14 + 7 * (3 * k + 3) ≤ (2 * (M * (n + 1))) * (14 + 7 * (3 * k + 3)) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.mul_pos (by wr_omega) (Nat.succ_pos n)))
  have hln_eq : 8 + (8 + (M * (n + 1) + (3 * (M * (n + 1))) * (3 * k + 3 + 4) + 8) +
      (12 * (M * (n + 1)) + 16)) +
      ((2 * (M * (n + 1))) * (14 + 7 * (3 * k + 3)) + 6 * (3 * k + 3) + 32) =
      dynShrinkLeanNeed M k n := rfl
  refine ⟨⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩, hz_le⟩

/-- Credit-budget bound combining Phases 1, 2a, 2b, and the `2 * (n + cap)` scratch zeroing `fill`
into `(K1 + K2a + K2b + 4 * Kfill + 300) * ((n + 1) * dynShrinkCostConst M k numColors φ)`. -/
lemma dynShrink_credit_bound {M k numColors n cap K1 K2a K2b Kfill : ℕ}
    {φ : MSO2Formula numColors}
    (hcap : cap = dynCap M k n) :
    let CC := dynShrinkCostConst M k numColors φ
    K1 * ((n + 1) * CC) + K2a * ((n + 1) * CC) + K2b * ((n + 1) * CC) +
      Kfill * (2 * (n + cap) + 1) + 250 ≤
    (K1 + K2a + K2b + 4 * Kfill + 300) * ((n + 1) * CC) := by
  dsimp only
  wr_set CC := dynShrinkCostConst M k numColors φ
  wr_set X := (n + 1) * CC
  have hCC1 : 1 ≤ CC := by unfold CC dynShrinkCostConst; dsimp only; wr_omega
  have hX1 : 1 ≤ X := Nat.mul_pos (Nat.succ_pos n) hCC1
  have hcap_lin : cap ≤ dynCapFactor M k * (n + 1) := hcap ▸ dynCap_le_factor_mul M k n
  have hCF_le : dynCapFactor M k ≤ CC := by
    unfold CC dynShrinkCostConst; dsimp only
    have hpos : 1 ≤ dynBagCap k * dynBagCap k + clEvalCost (leanSmallClosureC k) (dynEllAut k) +
        witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 16 := by wr_omega
    have := Nat.le_mul_of_pos_right (dynCapFactor M k) hpos
    wr_omega
  have hcap_X : cap ≤ X := by
    calc cap ≤ dynCapFactor M k * (n + 1) := hcap_lin
      _ = (n + 1) * dynCapFactor M k := by ring
      _ ≤ (n + 1) * CC := Nat.mul_le_mul_left _ hCF_le
  have hn_X : n + 1 ≤ X := Nat.le_mul_of_pos_right _ hCC1
  have hfill_le : 2 * (n + cap) + 1 ≤ 4 * X := by wr_omega
  have hf1 : Kfill * (2 * (n + cap) + 1) ≤ Kfill * (4 * X) := Nat.mul_le_mul_left Kfill hfill_le
  have h250 : 250 ≤ 300 * X := by wr_omega
  have hr : (K1 + K2a + K2b + 4 * Kfill + 300) * X =
      K1 * X + K2a * X + K2b * X + Kfill * (4 * X) + 300 * X := by ring
  wr_omega

end MinorDecomp.Dyn
