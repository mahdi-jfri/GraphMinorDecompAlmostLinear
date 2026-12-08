module

public import MinorDecomp.Dyn.WramShrinkReclaim

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shrinking Driver Phase 1 (`dynShrinkPhase1`, `[Dyn2023, Lemma 3.9]`)

Extracts the live simple graph `G₀` from all active and retired slots (`tdExtractGraph`), zeroes the
bump arena (`fill`), runs `tdLeanToShallow` at width `k` via `tdLeanToShallowReclaimSpec`, installs
the shallow decomposition into active slots `0..ms-1` with zeroed retired slots and reset free stack
(`tdShrinkInstall`), updates `(mLive, root, nFree)` in `DynHdr`, and reclaims the bump arena back to
`Assn.block` in time `O_{M, k, numColors, |φ|}(n + 1)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-- Phase 1 of `dynShrink`: extracts `G₀`, runs `tdLeanToShallow` at width `k`, installs `D_out`
into the active TD slots `0..ms-1`, updates `(mLive, root, nFree)` in `DynHdr`, and reclaims the
bump arena back into `Assn.block`. Returns `mG = G0.m`. -/
wram_def dynShrinkPhase1 (extractP fillP leanP installP : ℕ) (pActiveHdr, pScr) {
  n := mem[pActiveHdr]
  k := mem[pActiveHdr + 1]
  B := mem[pActiveHdr + 4]
  cap := mem[pActiveHdr + 6]
  M := mem[pActiveHdr + 35]
  pPar := mem[pActiveHdr + 15]
  pLeft := mem[pActiveHdr + 16]
  pRight := mem[pActiveHdr + 17]
  pBagLen := mem[pActiveHdr + 18]
  pBag := mem[pActiveHdr + 19]
  pEdges := mem[pActiveHdr + 20]
  pFree := mem[pActiveHdr + 31]
  capPairs := k * n + 1
  pOutHdr := pScr + 2 + 2 * capPairs
  hp := pOutHdr + 9
  bBud := M * (n + 1)
  b0 := 3 * k + 3
  leanNeed := 8 + (8 + (bBud + (3 * bBud) * (b0 + 4) + 8) + (12 * bBud + 16)) +
    ((2 * bBud) * (14 + 7 * b0) + 6 * b0 + 32)
  mG := extractP(pBagLen, pBag, pEdges, cap, n, B, pScr)
  _f := fillP(hp, leanNeed, 0)
  hpEnd := leanP(k, pScr, 2 + 2 * mG, hp, pOutHdr)
  rootOut := mem[pOutHdr]
  ms := mem[pOutHdr + 1]
  capOut := mem[pOutHdr + 2]
  pOutPar := mem[pOutHdr + 3]
  pOutLeft := mem[pOutHdr + 4]
  pOutRight := mem[pOutHdr + 5]
  pOutBL := mem[pOutHdr + 6]
  pOutBag := mem[pOutHdr + 7]
  nFree := installP(pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, ms, capOut, 9 * k + 9,
    pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree, cap, B)
  mem[pActiveHdr + 7] := ms
  mem[pActiveHdr + 8] := rootOut
  mem[pActiveHdr + 32] := nFree
  return mG
}

structure ShrinkPhase1In where
  numColors : ℕ
  m : ℕ
  M : ℕ
  k : ℕ
  φ : MSO2Formula numColors
  h : DynHdr
  a : DynTDArrays
  s : ColoredGraph numColors
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ

def dynShrinkPhase1Spec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec ShrinkPhase1In where
  pre := fun d args =>
    ⨆ (pActiveHdr : ℕ) (pScr : ℕ),
      let capPairs := d.k * d.s.n + 1
      let scr1 := (2 + 2 * capPairs) + 9 + dynShrinkLeanNeed d.M d.k d.s.n
      ⌜args = [pActiveHdr, pScr] ∧
        DynTDCoreValid d.M d.k d.φ d.h d.a d.s d.D d.nid ∧
        d.s.HasTreewidthAtMost d.k ∧
        C (d.k + 2) + C' * (d.k + 1) ≤ d.M ∧
        pActiveHdr + 36 < 2 ^ ws ∧
        pScr + dynShrinkScrWords d.M d.k d.s.n + 256 < 2 ^ ws ∧
        dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws⌝ *
      Assn.list pActiveHdr d.h.toList *
      Assn.list d.h.pPar d.a.par * Assn.list d.h.pLeft d.a.left * Assn.list d.h.pRight d.a.right *
      Assn.list d.h.pBagLen d.a.bagLen * Assn.list d.h.pBag d.a.bag * Assn.list d.h.pEdges d.a.edges *
      Assn.list d.h.pFree d.a.freeStack *
      Assn.block pScr scr1
  post := fun d args mG =>
    ⨆ (pActiveHdr : ℕ) (pScr : ℕ) (ms : ℕ) (rootOut : ℕ)
      (par' : List ℕ) (left' : List ℕ) (right' : List ℕ)
      (bl' : List ℕ) (bag' : List ℕ) (free' : List ℕ) (G0 : Graph),
      let capPairs := d.k * d.s.n + 1
      let h' : DynHdr := { d.h with mLive := ms, root := rootOut, nFree := d.h.cap - ms }
      ⌜args = [pActiveHdr, pScr] ∧
        G0 = ⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ ∧
        mG = G0.m ∧ G0.IsSimple ∧ G0.adj = d.s.adj ∧ G0.n = d.s.n ∧ G0.m ≤ d.k * d.s.n ∧
        1 ≤ ms ∧ ms < leanShrinkThreshLin d.M d.k d.s.n ∧ ms ≤ d.h.cap ∧
        bl'.length = d.h.cap ∧ bag'.length = d.h.cap * d.h.B ∧ free'.length = d.h.cap ∧
        (∀ x < d.h.cap, ms ≤ x → bl'.getD x 0 = 0 ∧ par'.getD x d.h.cap = d.h.cap) ∧
        free'.take (d.h.cap - ms) = (List.range (d.h.cap - ms)).map (ms + ·) ∧
        ∃ D_out : RootedTD (Fin ms),
          D_out.IsRootedTD d.s.adj (Finset.range d.s.n) ∧
          D_out.tree.IsBinary ∧
          D_out.WidthAtMost (leanDynWidth d.k) ∧
          D_out.tree.root.1 = rootOut ∧
          D_out.tree.height D_out.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
          2 * tdPotential (leanDynWidth d.k) D_out ≤ leanShrinkThreshLin d.M d.k d.s.n ∧
          FlatBinTree ms d.h.cap D_out par' left' right' ∧
          (∀ x : Fin ms, bl'.getD x.1 0 = (D_out.bag x).card ∧
            flatRow bag' d.h.B x.1 = encodeBagRow d.h.B (D_out.bag x))⌝ *
      Assn.list pActiveHdr h'.toList *
      Assn.list d.h.pPar par' * Assn.list d.h.pLeft left' * Assn.list d.h.pRight right' *
      Assn.list d.h.pBagLen bl' * Assn.list d.h.pBag bag' *
      Assn.list d.h.pEdges (List.replicate (d.h.cap * (d.h.B * d.h.B)) 0) *
      Assn.list d.h.pFree free' *
      Assn.list pScr G0.encode *
      Assn.block (pScr + G0.encode.length) (2 * (capPairs - G0.m)) *
      Assn.block (pScr + 2 + 2 * capPairs) (9 + dynShrinkLeanNeed d.M d.k d.s.n)

private lemma phase1_word_bounds {ws M k numColors n pScr : ℕ} {φ : MSO2Formula numColors}
    (hpScr : pScr + dynShrinkScrWords M k n + 256 < 2 ^ ws)
    (hwb : dynShrinkWordBound M k numColors φ n < 2 ^ ws) :
    let capPairs := k * n + 1
    let ln := dynShrinkLeanNeed M k n
    let bBud := M * (n + 1)
    let b0 := 3 * k + 3
    1 < 2 ^ ws ∧
    k * n < 2 ^ ws ∧ capPairs < 2 ^ ws ∧ 2 * capPairs < 2 ^ ws ∧
    pScr + 2 < 2 ^ ws ∧ pScr + 2 + 2 * capPairs < 2 ^ ws ∧
    pScr + 2 + 2 * capPairs + 9 < 2 ^ ws ∧
    pScr + 2 + 2 * capPairs + 9 + ln + 256 < 2 ^ ws ∧
    bBud < 2 ^ ws ∧ b0 < 2 ^ ws ∧ 3 * bBud < 2 ^ ws ∧
    (3 * bBud) * (b0 + 4) < 2 ^ ws ∧ 2 * bBud < 2 ^ ws ∧
    (2 * bBud) * (14 + 7 * b0) < 2 ^ ws ∧ 14 + 7 * b0 < 2 ^ ws ∧ ln < 2 ^ ws ∧
    n + dynCap M k n * (dynBagCap k * dynBagCap k) + 2 * (k * n + 1) + 4 * dynCap M k n + 512 < 2 ^ ws ∧
    dynCap M k n * (dynBagCap k * dynBagCap k) + ln + dynBagCap k + dynCap M k n + 64 < 2 ^ ws ∧
    9 * k + 9 < 2 ^ ws ∧ ln + 3 * k + 256 < 2 ^ ws := by
  have hsub := dynShrinkLeanNeed_subbounds M k n
  have hwb_ge : dynShrinkScrWords M k n + dynCap M k n * (dynBagCap k * dynBagCap k) +
      4 * dynCap M k n + 4 * n + 512 ≤ dynShrinkWordBound M k numColors φ n := by
    unfold dynShrinkWordBound; dsimp only; wr_omega
  have h2cp_scr : 2 * (k * n + 1) ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords; dsimp only; wr_omega
  have hlnB_scr : dynShrinkLeanNeed M k n + dynBagCap k ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords; dsimp only; wr_omega
  have h9k : 9 * k + 9 ≤ dynBagCap k := by unfold dynBagCap dynEllAut leanDynWidth; wr_omega
  have h9k_ws : 9 * k + 9 < 2 ^ ws := by
    have : 9 * k + 9 ≤ dynShrinkLeanNeed M k n := by unfold dynShrinkLeanNeed; dsimp only; wr_omega
    wr_omega
  have h14_7b0 : 14 + 7 * (3 * k + 3) ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords dynBagCap dynEllAut leanDynWidth; dsimp only; wr_omega
  have h3k_scr : dynShrinkLeanNeed M k n + 3 * k ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords dynBagCap dynEllAut leanDynWidth; dsimp only; wr_omega
  dsimp only at hsub ⊢
  wr_omega

private lemma phase1_shrink_bounds {M k n K_orig ms capOut : ℕ}
    {D_out : RootedTD (Fin ms)}
    (hM1 : 1 ≤ M) (hK_le_M : K_orig ≤ M * (n + 1))
    (hms_le_4K : ms ≤ 4 * K_orig) (hco_le_4K : capOut ≤ 4 * K_orig)
    (hD_ht : D_out.tree.height D_out.tree.root ≤ 24 * Nat.log 2 K_orig + 25)
    (hD_pot : ∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (9 * k + 9) * (18 * K_orig)) :
    ms < leanShrinkThreshLin M k n ∧
    ms ≤ dynCap M k n ∧
    capOut ≤ dynCap M k n ∧
    capOut * (9 * k + 9) ≤ dynCap M k n * (dynBagCap k * dynBagCap k) ∧
    D_out.tree.height D_out.tree.root < leanHeightLimitLin M k n ∧
    2 * tdPotential (leanDynWidth k) D_out ≤ leanShrinkThreshLin M k n := by
  have hhg_pos : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
  have h4K_lt : 4 * K_orig < leanShrinkThreshLin M k n := by
    unfold leanShrinkThreshLin
    have h4 : 4 * K_orig ≤ 4 * (M * (n + 1)) := Nat.mul_le_mul_left 4 hK_le_M
    have h36 : 4 * (M * (n + 1)) ≤ 36 * gFun (leanDynWidth k) (leanDynWidth k + 1) * (M * (n + 1)) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have hr : 36 * gFun (leanDynWidth k) (leanDynWidth k + 1) * (M * (n + 1)) =
        36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) := by ring
    wr_omega
  have hms_lt : ms < leanShrinkThreshLin M k n := lt_of_le_of_lt hms_le_4K h4K_lt
  have hms_cap : ms ≤ dynCap M k n :=
    le_trans (le_of_lt hms_lt) (dynShrinkThreshLin_le_dynCap M k n)
  have hco_cap : capOut ≤ dynCap M k n :=
    le_trans hco_le_4K (le_trans (le_of_lt h4K_lt) (dynShrinkThreshLin_le_dynCap M k n))
  have h9_le : 9 * k + 9 ≤ dynBagCap k * dynBagCap k := by
    have h1 : 9 * k + 9 ≤ dynBagCap k := by unfold dynBagCap dynEllAut leanDynWidth; wr_omega
    exact le_trans h1 (Nat.le_mul_self _)
  have hpot : 2 * tdPotential (leanDynWidth k) D_out ≤ leanShrinkThreshLin M k n := by
    have h1 := hD_pot (leanDynWidth k)
    have hg_mono : gFun (leanDynWidth k) (9 * k + 9) ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) :=
      gFun_mono (by unfold leanDynWidth; wr_omega)
    have h2 : tdPotential (leanDynWidth k) D_out ≤
        gFun (leanDynWidth k) (leanDynWidth k + 1) * (18 * (M * (n + 1))) :=
      le_trans h1 (Nat.mul_le_mul hg_mono (Nat.mul_le_mul_left 18 hK_le_M))
    unfold leanShrinkThreshLin
    have hmul : 2 * (gFun (leanDynWidth k) (leanDynWidth k + 1) * (18 * (M * (n + 1)))) =
        36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) := by ring
    wr_omega
  exact ⟨hms_lt, hms_cap, hco_cap, Nat.mul_le_mul hco_cap h9_le,
    lt_of_le_of_lt hD_ht (shallow_height_lt_limit hM1 hK_le_M), hpot⟩

private lemma phase1_credit_bound {M k numColors n cap llen bud Kex Kfill Klean Kinst : ℕ}
    {φ : MSO2Formula numColors}
    (hM1 : 1 ≤ M) (hcap : cap = dynCap M k n) (hllen : llen = dynShrinkLeanNeed M k n)
    (hbud : bud ≤ M * (n + 1)) :
    Kex * (cap * (dynBagCap k * dynBagCap k + 1) + 1) +
      Kfill * (llen + 1) +
      Klean * ((bud + 1) * (3 * k + 4)) +
      Kinst * (cap * (dynBagCap k * dynBagCap k) + 1) + 350 ≤
    (Kex + Kfill + Klean + Kinst + 400) * ((n + 1) * dynShrinkCostConst M k numColors φ) := by
  wr_set CC := dynShrinkCostConst M k numColors φ
  wr_set X := (n + 1) * CC
  have hcap_lin : cap ≤ dynCapFactor M k * (n + 1) := hcap ▸ dynCap_le_factor_mul M k n
  have hcost_ex : cap * (dynBagCap k * dynBagCap k + 1) + 1 ≤ X := by
    unfold X CC dynShrinkCostConst; dsimp only
    have h1 := Nat.mul_le_mul_right (dynBagCap k * dynBagCap k + 1) hcap_lin
    have h2 : dynCapFactor M k * (n + 1) * (dynBagCap k * dynBagCap k + 1) =
        (n + 1) * (dynCapFactor M k * (dynBagCap k * dynBagCap k + 1)) := by ring
    have h3 : dynCapFactor M k * (dynBagCap k * dynBagCap k + 1) + 1 ≤
        dynCapFactor M k * (dynBagCap k * dynBagCap k + clEvalCost (leanSmallClosureC k) (dynEllAut k) +
          witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 16) +
        M * (26 * dynBagCap k + 64) + 128 := by
      have : dynBagCap k * dynBagCap k + 1 ≤
          dynBagCap k * dynBagCap k + clEvalCost (leanSmallClosureC k) (dynEllAut k) +
          witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 16 := by wr_omega
      have := Nat.mul_le_mul_left (dynCapFactor M k) this
      wr_omega
    have h4 := Nat.mul_le_mul_left (n + 1) h3
    have h5 : (n + 1) * (dynCapFactor M k * (dynBagCap k * dynBagCap k + 1) + 1) =
        (n + 1) * (dynCapFactor M k * (dynBagCap k * dynBagCap k + 1)) + (n + 1) := by ring
    wr_omega
  have hcost_fill : llen + 1 ≤ X := by
    rw [hllen]
    have hln := dynShrinkLeanNeed_le_cost hM1 k n
    unfold X CC dynShrinkCostConst; dsimp only
    have h2 : M * (26 * dynBagCap k + 64) + 128 + 1 ≤
        dynCapFactor M k * (dynBagCap k * dynBagCap k + clEvalCost (leanSmallClosureC k) (dynEllAut k) +
          witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 16) +
        M * (26 * dynBagCap k + 64) + 128 := by
      have : 1 ≤ dynCapFactor M k := by
        unfold dynCapFactor; dsimp only; exact Nat.mul_pos (by wr_omega) (by wr_omega)
      wr_nlinarith
    have h3 := Nat.mul_le_mul_left (n + 1) h2
    have h4 : (n + 1) * (M * (26 * dynBagCap k + 64) + 128 + 1) =
        (n + 1) * (M * (26 * dynBagCap k + 64) + 128) + (n + 1) := by ring
    wr_omega
  have hcost_lean : (bud + 1) * (3 * k + 4) ≤ X := by
    have h1 : (bud + 1) * (3 * k + 4) ≤ (M * (n + 1) + 1) * (3 * k + 4) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (M * (n + 1) + 1) * (3 * k + 4) ≤ (n + 1) * (M * (3 * k + 4) + (3 * k + 4)) := by
      have : (n + 1) * (M * (3 * k + 4) + (3 * k + 4)) =
          M * (n + 1) * (3 * k + 4) + (n + 1) * (3 * k + 4) := by ring
      have : 1 * (3 * k + 4) ≤ (n + 1) * (3 * k + 4) := Nat.mul_le_mul_right _ (by wr_omega)
      have : (M * (n + 1) + 1) * (3 * k + 4) =
          M * (n + 1) * (3 * k + 4) + 1 * (3 * k + 4) := by ring
      wr_omega
    have h3 : M * (3 * k + 4) + (3 * k + 4) ≤ M * (26 * dynBagCap k + 64) + 128 := by
      have hB : 3 * k + 4 ≤ dynBagCap k := by unfold dynBagCap dynEllAut leanDynWidth; wr_omega
      have hM_mul : M * (3 * k + 4) + 1 * (3 * k + 4) ≤ M * (2 * dynBagCap k) := by
        have h1' : M * (3 * k + 4) ≤ M * dynBagCap k := Nat.mul_le_mul_left M hB
        have h2' : 1 * (3 * k + 4) ≤ M * dynBagCap k := Nat.mul_le_mul hM1 hB
        have : M * (2 * dynBagCap k) = M * dynBagCap k + M * dynBagCap k := by ring
        wr_omega
      have : M * (2 * dynBagCap k) ≤ M * (26 * dynBagCap k + 64) :=
        Nat.mul_le_mul_left M (by wr_omega)
      wr_omega
    have h4 : M * (26 * dynBagCap k + 64) + 128 ≤ CC := by unfold CC dynShrinkCostConst; dsimp only; wr_omega
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left (n + 1) (le_trans h3 h4)))
  have hcost_inst : cap * (dynBagCap k * dynBagCap k) + 1 ≤ X := by
    have : cap * (dynBagCap k * dynBagCap k) + 1 ≤ cap * (dynBagCap k * dynBagCap k + 1) + 1 := by
      have : cap * (dynBagCap k * dynBagCap k + 1) = cap * (dynBagCap k * dynBagCap k) + cap := by ring
      wr_omega
    exact le_trans this hcost_ex
  have hX1 : 1 ≤ X := by
    have hCC1 : 1 ≤ CC := by unfold CC dynShrinkCostConst; dsimp only; wr_omega
    exact Nat.mul_pos (Nat.succ_pos n) hCC1
  have h1 := Nat.mul_le_mul_left Kex hcost_ex
  have h2 := Nat.mul_le_mul_left Kfill hcost_fill
  have h3 := Nat.mul_le_mul_left Klean hcost_lean
  have h4 := Nat.mul_le_mul_left Kinst hcost_inst
  have h5 : 350 ≤ 400 * X := by wr_omega
  have hr : (Kex + Kfill + Klean + Kinst + 400) * X =
      Kex * X + Kfill * X + Klean * X + Kinst * X + 400 * X := by ring
  wr_omega

private structure Sp1Eq {α : Sort*} (a b : α) : Prop where
  eq : a = b

private lemma sp1_se_hide_Q {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Sp1Eq Qpost Q → SE ws p names l c Hs s Qpost) :
    SE ws p names l c Hs s Q :=
  h Q ⟨rfl⟩

private lemma sp1_se_focus1 {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A : Assn} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, Sp1Eq F rest.prod → SE ws p names l c [A, F] s Q) :
    SE ws p names l c (A :: rest) s Q :=
  (h rest.prod ⟨rfl⟩).tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl

private lemma sp1_se_unfocus1 {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A F : Assn} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : Sp1Eq F rest.prod) (h : SE ws p names l c (A :: rest) s Q) :
    SE ws p names l c [A, F] s Q :=
  h.tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one, hF.eq]; exact le_rfl

private lemma phase1_reclaim_blocks {pOutHdr hp pOutPar capOut w9 hpEnd r S need : ℕ}
    {outPar outLeft outRight outBL outBag hdr9 : List ℕ}
    (h1 : outPar.length = capOut) (h2 : outLeft.length = capOut)
    (h3 : outRight.length = capOut) (h4 : outBL.length = capOut)
    (h5 : outBag.length = capOut * w9) (h9 : hdr9.length = 9)
    (h_hp : hp = pOutHdr + 9)
    (h_p1 : hp ≤ pOutPar)
    (h_p2 : pOutPar + 4 * capOut + capOut * w9 ≤ hpEnd)
    (h_p3 : hpEnd ≤ hp + S)
    (h_need : S + r = need) :
    Assn.list pOutHdr hdr9 *
      Assn.block hp (pOutPar - hp) *
      Assn.list pOutPar outPar *
      Assn.list (pOutPar + capOut) outLeft *
      Assn.list (pOutPar + capOut + capOut) outRight *
      Assn.list (pOutPar + capOut + capOut + capOut) outBL *
      Assn.list (pOutPar + capOut + capOut + capOut + capOut) outBag *
      Assn.block (pOutPar + 4 * capOut + capOut * w9) (hpEnd - (pOutPar + 4 * capOut + capOut * w9)) *
      Assn.free hpEnd r *
      Assn.block (hpEnd + r) (hp + S - hpEnd) ≤
    Assn.block pOutHdr (9 + need) := by
  have hb0 : Assn.list pOutHdr hdr9 ≤ Assn.block pOutHdr 9 := Assn.list_le_block h9
  have hb1 : Assn.list pOutPar outPar ≤ Assn.block pOutPar capOut := Assn.list_le_block h1
  have hb2 : Assn.list (pOutPar + capOut) outLeft ≤ Assn.block (pOutPar + capOut) capOut := Assn.list_le_block h2
  have hb3 : Assn.list (pOutPar + capOut + capOut) outRight ≤ Assn.block (pOutPar + capOut + capOut) capOut :=
    Assn.list_le_block h3
  have hb4 : Assn.list (pOutPar + capOut + capOut + capOut) outBL ≤
      Assn.block (pOutPar + capOut + capOut + capOut) capOut := Assn.list_le_block h4
  have hb5 : Assn.list (pOutPar + capOut + capOut + capOut + capOut) outBag ≤
      Assn.block (pOutPar + capOut + capOut + capOut + capOut) (capOut * w9) := Assn.list_le_block h5
  have hfr : Assn.free hpEnd r ≤ Assn.block hpEnd r := free_le_block_lb hpEnd r
  have hm12 : Assn.block pOutPar capOut * Assn.block (pOutPar + capOut) capOut =
      Assn.block pOutPar (2 * capOut) := by
    rw [← Assn.block_add, show capOut + capOut = 2 * capOut by omega]
  have hm123 : Assn.block pOutPar (2 * capOut) * Assn.block (pOutPar + capOut + capOut) capOut =
      Assn.block pOutPar (3 * capOut) := by
    rw [show pOutPar + capOut + capOut = pOutPar + 2 * capOut by omega, ← Assn.block_add,
      show 2 * capOut + capOut = 3 * capOut by omega]
  have hm1234 : Assn.block pOutPar (3 * capOut) * Assn.block (pOutPar + capOut + capOut + capOut) capOut =
      Assn.block pOutPar (4 * capOut) := by
    rw [show pOutPar + capOut + capOut + capOut = pOutPar + 3 * capOut by omega, ← Assn.block_add,
      show 3 * capOut + capOut = 4 * capOut by omega]
  have hm_out : Assn.block pOutPar (4 * capOut) *
      Assn.block (pOutPar + capOut + capOut + capOut + capOut) (capOut * w9) =
      Assn.block pOutPar (4 * capOut + capOut * w9) := by
    rw [show pOutPar + capOut + capOut + capOut + capOut = pOutPar + 4 * capOut by omega, ← Assn.block_add]
  have hm_pre : Assn.block hp (pOutPar - hp) * Assn.block pOutPar (4 * capOut + capOut * w9) =
      Assn.block hp (pOutPar - hp + (4 * capOut + capOut * w9)) := by
    have heq : pOutPar = hp + (pOutPar - hp) := by omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]
  have hm_end : Assn.block hp (pOutPar - hp + (4 * capOut + capOut * w9)) *
      Assn.block (pOutPar + 4 * capOut + capOut * w9) (hpEnd - (pOutPar + 4 * capOut + capOut * w9)) =
      Assn.block hp (hpEnd - hp) := by
    have heq : pOutPar + 4 * capOut + capOut * w9 = hp + (pOutPar - hp + (4 * capOut + capOut * w9)) := by omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]; exact congrArg (Assn.block hp) (by omega)
  have hm_r : Assn.block hp (hpEnd - hp) * Assn.block hpEnd r = Assn.block hp (hpEnd - hp + r) := by
    have heq : hpEnd = hp + (hpEnd - hp) := by omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]
  have hm_all : Assn.block hp (hpEnd - hp + r) * Assn.block (hpEnd + r) (hp + S - hpEnd) =
      Assn.block hp need := by
    have heq : hpEnd + r = hp + (hpEnd - hp + r) := by omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]; exact congrArg (Assn.block hp) (by omega)
  have hm_fin : Assn.block pOutHdr 9 * Assn.block hp need = Assn.block pOutHdr (9 + need) := by
    rw [h_hp, ← Assn.block_add]
  have hle : Assn.list pOutHdr hdr9 *
      Assn.block hp (pOutPar - hp) *
      Assn.list pOutPar outPar *
      Assn.list (pOutPar + capOut) outLeft *
      Assn.list (pOutPar + capOut + capOut) outRight *
      Assn.list (pOutPar + capOut + capOut + capOut) outBL *
      Assn.list (pOutPar + capOut + capOut + capOut + capOut) outBag *
      Assn.block (pOutPar + 4 * capOut + capOut * w9) (hpEnd - (pOutPar + 4 * capOut + capOut * w9)) *
      Assn.free hpEnd r *
      Assn.block (hpEnd + r) (hp + S - hpEnd) ≤
      Assn.block pOutHdr 9 *
        Assn.block hp (pOutPar - hp) *
        Assn.block pOutPar capOut *
        Assn.block (pOutPar + capOut) capOut *
        Assn.block (pOutPar + capOut + capOut) capOut *
        Assn.block (pOutPar + capOut + capOut + capOut) capOut *
        Assn.block (pOutPar + capOut + capOut + capOut + capOut) (capOut * w9) *
        Assn.block (pOutPar + 4 * capOut + capOut * w9) (hpEnd - (pOutPar + 4 * capOut + capOut * w9)) *
        Assn.block hpEnd r *
        Assn.block (hpEnd + r) (hp + S - hpEnd) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hb0 le_rfl) hb1) hb2) hb3) hb4) hb5) le_rfl) hfr) le_rfl
  refine le_trans hle (le_of_eq ?_)
  have hre : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Assn),
      a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 =
      a0 * ((((a1 * ((((a2 * a3) * a4) * a5) * a6)) * a7) * a8) * a9) := by
    intros; ac_rfl
  rw [hre, hm12, hm123, hm1234, hm_out, hm_pre, hm_end, hm_r, hm_all, hm_fin]

set_option maxHeartbeats 800000 in
theorem dynShrinkPhase1_meets {ws : ℕ} {prog : Program} {f extractP fillP leanP installP : ℕ}
    {C : ℕ → ℕ} {C' Kex Kfill Klean Kinst : ℕ}
    (hf : prog.procs[f]? = some (dynShrinkPhase1 extractP fillP leanP installP))
    (hex : Meets ws prog extractP ((tdExtractGraphSpec ws).withCost fun d _ => Kex * (d.m * (d.B * d.B + 1) + 1)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1)))
    (hlean : Meets ws prog leanP ((tdLeanToShallowReclaimSpec ws C C').withCost fun d _ =>
      Klean * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))))
    (hinst : Meets ws prog installP ((tdShrinkInstallSpec ws).withCost fun d _ =>
      Kinst * (d.cap * (d.B * d.B) + 1))) :
    Meets ws prog f ((dynShrinkPhase1Spec ws C C').withCost fun d _ =>
      (Kex + Kfill + Klean + Kinst + 400) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) := by
  sep_enter d with hv htw hCM hpHdr_ws hpScr_ws hws
  refine sp1_se_hide_Q fun Qpost hQpost => ?_
  have hlen36 : d.h.toList.length = 36 := d.h.toList_length
  have hM1 : 1 ≤ d.M := hv.one_le_M
  have hp := hv.params
  have hn_eq : d.h.n = d.s.n := hp.1
  have hk_eq : d.h.k = d.k := hp.2.1
  have hB_eq : d.h.B = dynBagCap d.k := hp.2.2.2.2.1
  have hcap_eq : d.h.cap = dynCap d.M d.k d.s.n := hp.2.2.2.2.2.2.1
  have hM_eq : d.h.M = d.M := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hB_ge19 : 19 ≤ d.h.B := hB_eq ▸ dynBagCap_ge_19 d.k
  have hB3_lt_B : 9 * d.k + 9 < dynBagCap d.k := by unfold dynBagCap dynEllAut leanDynWidth; wr_omega
  obtain ⟨h1_ws, hkn_ws, hcp_ws, h2cp_ws, hpScr2_ws, hpOut_ws, hhp_ws, hhp_end_ws,
      hBbud_ws, hb0_ws, h3b_ws, h3b4_ws, h2b_ws, h2b7_ws, h14b0_ws, hln_ws, hcapBB_ws, hinst_ln_ws,
      h9k9_ws, hln_3k_ws⟩ :=
    phase1_word_bounds hpScr_ws hws
  rw [← hcap_eq] at hcapBB_ws hinst_ln_ws
  -- Pure graph extraction facts before running `tdExtractGraph`:
  have hG0_bud := extractGraph_tw_budget hv htw hCM
  have hG0_simp : (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).IsSimple := hG0_bud.1
  have hG0_adj : (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).adj = d.s.adj := hG0_bud.2.1
  have hG0_not_tw : ¬ (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).TreewidthGt d.k := hG0_bud.2.2.1
  have hG0_m_le : (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).m ≤ d.k * d.s.n := hG0_bud.2.2.2.1
  have hG0_b_le : leanBudget (C (d.k + 2)) C' ⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ ≤ d.M * (d.s.n + 1) := hG0_bud.2.2.2.2
  have hG0_len : (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).encode.length =
      2 + 2 * (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).m := by
    rw [graph_encode_eq_cons_flatPairs]; simp [flatPairs_length, Graph.m]; wr_omega
  have hsp_le : leanShallowSpace (C (d.k + 2)) C' d.k ⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ ≤
      dynShrinkLeanNeed d.M d.k d.s.n :=
    leanShallowSpace_le_dynShrinkLeanNeed hG0_b_le
  -- Array lengths from `hv.clRep`:
  have hpar_len : d.a.par.length = d.h.cap := hv.clRep.wellSized.2.1
  have hleft_len : d.a.left.length = d.h.cap := hv.clRep.wellSized.2.2.1
  have hright_len : d.a.right.length = d.h.cap := hv.clRep.wellSized.2.2.2.1
  have hbl_len : d.a.bagLen.length = d.h.cap := hv.clRep.wellSized.2.2.2.2.1
  have hbag_len : d.a.bag.length = d.h.cap * dynBagCap d.k := hv.clRep.wellSized.2.2.2.2.2.1
  have hedg_len : d.a.edges.length = d.h.cap * (dynBagCap d.k * dynBagCap d.k) := hv.clRep.wellSized.2.2.2.2.2.2.1
  have hfree_len : d.a.freeStack.length = d.h.cap := hv.free_len
  have hbl_le_B : ∀ x < d.h.cap, d.a.bagLen.getD x 0 ≤ dynBagCap d.k := by
    intro x hx
    by_cases hlive : ∃ v : Fin d.m, d.nid v = x
    · rcases hlive with ⟨v, rfl⟩
      have hblv := hv.clRep.bagLen_eq v
      dsimp only [DynTDArrays.toClFlatTD] at hblv
      rw [hblv]
      have := hv.width_le v; unfold dynBagCap dynEllAut; wr_omega
    · push Not at hlive
      rw [(hv.retired_zero x hx hlive).1]; wr_omega
  -- Drop heavy hypotheses (any mentioning `dynShrinkScrWords`/`dynCap`/`witnessDTA`) BEFORE `sep_step`:
  clear hv hp htw hCM hws hpScr_ws hG0_bud
  -- Read `DynHdr` fields (focusing `d.h.toList`, only 2 live atoms and hidden Q):
  refine sp1_se_focus1 fun Fhdr hFhdr => ?_
  sep_step -- n := mem[pActiveHdr]
  sep_step -- k := mem[pActiveHdr + 1]
  sep_step -- B := mem[pActiveHdr + 4]
  sep_step -- cap := mem[pActiveHdr + 6]
  sep_step -- M := mem[pActiveHdr + 35]
  sep_step -- pPar := mem[pActiveHdr + 15]
  sep_step -- pLeft := mem[pActiveHdr + 16]
  sep_step -- pRight := mem[pActiveHdr + 17]
  sep_step -- pBagLen := mem[pActiveHdr + 18]
  sep_step -- pBag := mem[pActiveHdr + 19]
  sep_step -- pEdges := mem[pActiveHdr + 20]
  sep_step -- pFree := mem[pActiveHdr + 31]
  subst_vars
  simp only [dynHdr_get_0, dynHdr_get_1, dynHdr_get_4, dynHdr_get_6, dynHdr_get_35,
    dynHdr_get_15, dynHdr_get_16, dynHdr_get_17, dynHdr_get_18, dynHdr_get_19,
    dynHdr_get_20, dynHdr_get_31]
  rw [hn_eq, hk_eq, hB_eq, hM_eq]
  sep_step -- capPairs := k * n + 1
  sep_step -- pOutHdr := pScr + 2 + 2 * capPairs
  sep_step -- hp := pOutHdr + 9
  sep_step -- bBud := M * (n + 1)
  sep_step -- b0 := 3 * k + 3
  subst_vars
  have hln_unfold : 8 + (8 + (d.M * (d.s.n + 1) + (3 * (d.M * (d.s.n + 1))) * (3 * d.k + 3 + 4) + 8) +
      (12 * (d.M * (d.s.n + 1)) + 16)) +
      ((2 * (d.M * (d.s.n + 1))) * (14 + 7 * (3 * d.k + 3)) + 6 * (3 * d.k + 3) + 32) < 2 ^ ws := hln_ws
  sep_step -- leanNeed := ...
  subst_vars
  clear hln_unfold
  refine sp1_se_unfocus1 hFhdr ?_
  sep_words
  -- Split `Assn.block pScr scr1` in 2-atom steps:
  sep_apply (show Assn.block pScr ((2 + 2 * (d.k * d.s.n + 1)) + 9 + dynShrinkLeanNeed d.M d.k d.s.n) =
      Assn.block pScr (2 + 2 * (d.k * d.s.n + 1)) *
      Assn.block (pScr + 2 + 2 * (d.k * d.s.n + 1)) (9 + dynShrinkLeanNeed d.M d.k d.s.n) by
    rw [show pScr + 2 + 2 * (d.k * d.s.n + 1) = pScr + (2 + 2 * (d.k * d.s.n + 1)) by wr_omega,
      ← Assn.block_add]; exact congrArg (Assn.block pScr) (by wr_omega))
  sep_apply (show Assn.block (pScr + 2 + 2 * (d.k * d.s.n + 1)) (9 + dynShrinkLeanNeed d.M d.k d.s.n) =
      Assn.block (pScr + 2 + 2 * (d.k * d.s.n + 1)) 9 *
      Assn.block (pScr + 2 + 2 * (d.k * d.s.n + 1) + 9) (dynShrinkLeanNeed d.M d.k d.s.n) by
    rw [← Assn.block_add])
  sep_apply (show Assn.block (pScr + 2 + 2 * (d.k * d.s.n + 1) + 9) (dynShrinkLeanNeed d.M d.k d.s.n) =
      ⨆ l : List ℕ, ⌜l.length = dynShrinkLeanNeed d.M d.k d.s.n⌝ *
        Assn.list (pScr + 2 + 2 * (d.k * d.s.n + 1) + 9) l from rfl)
  -- Call `extractP`:
  have hG0_edges_len : (extractGraphEdges (dynBagCap d.k) d.a.bagLen d.a.bag d.a.edges d.h.cap).length ≤
      d.k * d.s.n + 1 := by
    have : (⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ : Graph).m =
        (extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap).length := rfl
    rw [← hB_eq]; wr_omega
  sep_step from (ExtractGraphIn.mk d.h.cap d.s.n (dynBagCap d.k) (d.k * d.s.n + 1) d.a.bagLen d.a.bag d.a.edges)
  -- Call `fillP(hp, leanNeed, 0)`:
  have hl_eq_raw : 8 + (8 + (d.M * (d.s.n + 1) + 3 * (d.M * (d.s.n + 1)) * (3 * d.k + 3 + 4) + 8) +
      (12 * (d.M * (d.s.n + 1)) + 16)) +
      (2 * (d.M * (d.s.n + 1)) * (14 + 7 * (3 * d.k + 3)) + 6 * (3 * d.k + 3) + 32) = l.length :=
    (by assumption : l.length = dynShrinkLeanNeed d.M d.k d.s.n).symm
  sep_step from (l, 0)
  wr_set G0 : Graph := ⟨d.s.n, extractGraphEdges (dynBagCap d.k) d.a.bagLen d.a.bag d.a.edges d.h.cap⟩
  have hG0_eq : G0 = ⟨d.s.n, extractGraphEdges d.h.B d.a.bagLen d.a.bag d.a.edges d.h.cap⟩ := by
    dsimp only [G0]; rw [hB_eq]
  rw [← hG0_eq] at hG0_simp hG0_adj hG0_not_tw hG0_m_le hG0_b_le hG0_len hsp_le
  sep_apply (show Assn.list (pScr + 2 + 2 * (d.k * d.s.n + 1) + 9) (List.replicate l.length 0) =
      Assn.free (pScr + 2 + 2 * (d.k * d.s.n + 1) + 9) (leanShallowSpace (C (d.k + 2)) C' d.k G0 +
        (dynShrinkLeanNeed d.M d.k d.s.n - leanShallowSpace (C (d.k + 2)) C' d.k G0)) by
    unfold Assn.free; congr 1; exact congrArg (fun m => List.replicate m 0) (by wr_omega))
  -- Call `leanP(k, pScr, 2 + 2 * mG, hp, pOutHdr)`:
  have h2mG_eq : 2 + 2 * G0.m = G0.encode.length := hG0_len.symm
  sep_step from (LeanBinStageIn.mk d.k G0 (dynShrinkLeanNeed d.M d.k d.s.n - leanShallowSpace (C (d.k + 2)) C' d.k G0))
  clear hBbud_ws hb0_ws h3b_ws h3b4_ws h2b_ws h2b7_ws h14b0_ws hln_ws hln_3k_ws hhp_end_ws
  -- Read `pOutHdr[0..8)`:
  have h9_ws : pScr + 2 + 2 * (d.k * d.s.n + 1) + 7 < 2 ^ ws := by wr_omega
  sep_step -- rootOut := mem[pOutHdr]
  sep_step -- ms := mem[pOutHdr + 1]
  sep_step -- capOut := mem[pOutHdr + 2]
  sep_step -- pOutPar := mem[pOutHdr + 3]
  sep_step -- pOutLeft := mem[pOutHdr + 4]
  sep_step -- pOutRight := mem[pOutHdr + 5]
  sep_step -- pOutBL := mem[pOutHdr + 6]
  sep_step -- pOutBag := mem[pOutHdr + 7]
  subst_vars
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  -- Extract `D_out` and derive all shrinking bounds:
  obtain ⟨D_out, hD_td, hD_bin, hD_w9, hD_ht, hD_pot, hD_root, hD_flat⟩ :=
    (by assumption : ∃ D_out : RootedTD (Fin ms), _)
  have hK_le_M : K_orig ≤ d.M * (d.s.n + 1) := le_trans (by assumption) hG0_b_le
  obtain ⟨hms_lt_thresh, hms_le_cap0, hco_le_cap0, hcapOut_ws0, hD_ht_lim, hD_pot_le⟩ :=
    phase1_shrink_bounds hM1 hK_le_M (by assumption) (by assumption) hD_ht hD_pot
  have hms_le_cap : ms ≤ d.h.cap := hcap_eq ▸ hms_le_cap0
  have hco_le_cap : capOut ≤ d.h.cap := hcap_eq ▸ hco_le_cap0
  have hcapOut_ws : capOut * (9 * d.k + 9) ≤ d.h.cap * (dynBagCap d.k * dynBagCap d.k) := hcap_eq ▸ hcapOut_ws0
  -- Unpack `rcOutArraysAssn` and call `installP`:
  have hinst_ws : d.h.cap * (dynBagCap d.k * dynBagCap d.k) + capOut * (9 * d.k + 9) +
      capOut + d.h.cap + dynBagCap d.k + 64 < 2 ^ ws := by wr_omega
  have hB1 : 1 ≤ dynBagCap d.k := by wr_omega
  sep_apply (rcOutArraysAssn_def pOutPar capOut out)
  have hroot_par' : out.outPar.getD D_out.tree.root.1 capOut = capOut := by rw [hD_root]; assumption
  sep_step from (ShrinkInstallIn.mk ms capOut d.h.cap (9 * d.k + 9) (dynBagCap d.k)
    D_out out d.a.par d.a.left d.a.right d.a.bagLen d.a.bag d.a.edges d.a.freeStack)
  -- Reclaim the 5 output arrays + `pOutHdr` + `hp[0..leanNeed)` in ONE step:
  wr_set S := leanShallowSpace (C (d.k + 2)) C' d.k G0
  wr_set r := dynShrinkLeanNeed d.M d.k d.s.n - S
  wr_set hp := pScr + 2 + 2 * (d.k * d.s.n + 1) + 9
  sep_apply (phase1_reclaim_blocks (need := dynShrinkLeanNeed d.M d.k d.s.n)
    hD_flat.2.1 hD_flat.2.2.1 hD_flat.2.2.2.1 hD_flat.2.2.2.2.1
    hD_flat.2.2.2.2.2.1 (by simp : ([rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd] : List ℕ).length = 9)
    rfl (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega))
  -- Update `mLive`, `root`, `nFree` in `DynHdr`:
  sep_step -- mem[pActiveHdr + 7] := ms
  sep_step -- mem[pActiveHdr + 8] := rootOut
  sep_step -- mem[pActiveHdr + 32] := nFree
  have hnFree_eq : nFree = d.h.cap - ms := by assumption
  rw [hnFree_eq]
  sep_apply (show Assn.list pActiveHdr (((d.h.toList.set 7 ms).set 8 rootOut).set 32 (d.h.cap - ms)) =
      Assn.list pActiveHdr ({ d.h with mLive := ms, root := rootOut, nFree := d.h.cap - ms } : DynHdr).toList from
    congrArg (Assn.list pActiveHdr) (dynHdr_set_live_root_free d.h ms rootOut (d.h.cap - ms)))
  -- Assemble pure postconditions and credit bound before `return mG`:
  have hD_td_s : D_out.IsRootedTD d.s.adj (Finset.range d.s.n) := by rwa [hG0_adj] at hD_td
  have hD_w_dyn : D_out.WidthAtMost (leanDynWidth d.k) := fun v =>
    le_trans (hD_w9 v) (by unfold leanDynWidth; wr_omega)
  have hG0_n : G0.n = d.s.n := rfl
  have hbag'_len : bag'.length = d.h.cap * d.h.B := by rw [hB_eq]; assumption
  have hexD : ∃ D_out : RootedTD (Fin ms),
      D_out.IsRootedTD d.s.adj (Finset.range d.s.n) ∧
      D_out.tree.IsBinary ∧
      D_out.WidthAtMost (leanDynWidth d.k) ∧
      D_out.tree.root.1 = rootOut ∧
      D_out.tree.height D_out.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
      2 * tdPotential (leanDynWidth d.k) D_out ≤ leanShrinkThreshLin d.M d.k d.s.n ∧
      FlatBinTree ms d.h.cap D_out par' left' right' ∧
      (∀ x : Fin ms, bl'.getD x.1 0 = (D_out.bag x).card ∧
        flatRow bag' d.h.B x.1 = encodeBagRow d.h.B (D_out.bag x)) := by
    refine ⟨D_out, hD_td_s, hD_bin, hD_w_dyn, hD_root, hD_ht_lim, hD_pot_le, by assumption, ?_⟩
    intro x
    have hx := (by assumption : ∀ x : Fin ms, bl'.getD x.1 0 = (D_out.bag x).card ∧
      flatRow bag' (dynBagCap d.k) x.1 = encodeBagRow (dynBagCap d.k) (D_out.bag x)) x
    rw [hB_eq]; exact hx
  have hcr_tot := phase1_credit_bound (numColors := d.numColors) (φ := d.φ)
    (Kex := Kex) (Kfill := Kfill) (Klean := Klean) (Kinst := Kinst)
    hM1 hcap_eq (by assumption : l.length = dynShrinkLeanNeed d.M d.k d.s.n) hG0_b_le
  sep_apply (show Assn.list d.h.pEdges (List.replicate (d.h.cap * (dynBagCap d.k * dynBagCap d.k)) 0) =
      Assn.list d.h.pEdges (List.replicate (d.h.cap * (d.h.B * d.h.B)) 0) by rw [hB_eq])
  rw [hQpost.eq]
  sep_step -- return mG

end MinorDecomp.Dyn
