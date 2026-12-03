module

public import MinorDecomp.Dyn.WramDynAddEdgeFast
public import MinorDecomp.Dyn.WramDynAddEdgeSpec
public import MinorDecomp.Dyn.WramStrengthenSpec
public import MinorDecomp.Dyn.WramImproveHeightSpec

import MinorDecomp.Dyn.DynMSO2RepWs
import MinorDecomp.Dyn.WramDynAddEdgeFastPre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Dynamic Edge Insertion (`dynAddEdge`, `[Dyn2023, §7]`)

Implements and verifies `dynAddEdge (fastP strP ihP : ℕ) (b, u, v)`, the top-level deterministic
Word-RAM edge-insertion procedure for the dynamic MSO₂ data structure:

1. Calls `dynAddEdgeFast` (`fastP`) on `(b, u, v)`.
2. If `done == 1` (`u` and `v` already share a bag in `D`), returns `0` immediately with the
   tree decomposition potential unchanged and fast-path cost absorbed into `K * dynAddEdgeAmortWork`.
3. Otherwise (`done == 0`), loads `pScr := mem[b + 33]`, calls `dynStrengthen` (`strP`) on
   `(b, u, v, pScr)` (paying `K * (unit * (Φ(D) + dynStrengthenWork))` and receiving back
   `K * (unit * Φ(D₂))`), then calls `dynImproveHeight` (`ihP`) on `(b, pScr)` (paying
   `K * (unit * (Φ(D₂) + 1))` and receiving back `K * (unit * Φ(D'))` with both steady-state
   thresholds restored), and returns `0`.

Exports `dynAddEdge` and `dynAddEdge_meets`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Procedure Definition -/

section DynAddEdgeDef

/-- Top-level deterministic Word-RAM edge insertion procedure `dynAddEdge (b, u, v)`:
tries the shared-bag fast path `fastP`; on a miss, loads `pScr := mem[b + 33]` and runs
`dynStrengthen` (`strP`) followed by `dynImproveHeight` (`ihP`). -/
wram_def dynAddEdge (fastP strP ihP : ℕ) (b, u, v) {
  done := fastP(b, u, v)
  if done == 1 {
    return 0
  } else {
    pScr := mem[b + 33]
    _r1 := strP(b, u, v, pScr)
    _r2 := ihP(b, pScr)
    return 0
  }
}

end DynAddEdgeDef

/-! ## Section 2: Helper Lemmas (Scratch, Word-Size, Credits, Spec Specialization) -/

section DynAddEdgeHelpers

private lemma dynHdr_fixedEq_fields {h h' : DynHdr} (hf : h.FixedEq h') :
    h.pScr = h'.pScr ∧ h.scrSize = h'.scrSize ∧ h.n = h'.n ∧ h.cap = h'.cap := by
  rcases hf with ⟨hn, -, -, -, -, -, hcap, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hpScr, hscr, -⟩
  exact ⟨hpScr.symm, hscr.symm, hn.symm, hcap.symm⟩

private lemma dynScrZeroWords_add_strengthenScr_le_initScrSize {M k n : ℕ} {h : DynHdr}
    (hM : 1 ≤ M) (hn : h.n = n) (hcap : h.cap = dynCap M k n)
    (hscr : h.scrSize = dynInitScrSize M k n) :
    dynScrZeroWords h + dynStrengthenScrWords M k n ≤ h.scrSize := by
  have hlay := dynImprove_scr_layout hM hn hcap hscr
  unfold dynStrengthenScrWords
  rw [← hcap]
  wr_omega

private lemma dynStrengthenWordBound_le_dynWsNeed (M k numColors : ℕ)
    (φ : MSO2Formula numColors) (n : ℕ) :
    dynStrengthenWordBound M k numColors
      (witnessDTA (dynEllAut k) numColors φ).numStates n ≤
    dynWsNeed M k numColors φ n := by
  have h1 : 8 * dynCap M k n + n ≤ dynInitSpace M k numColors φ n := by
    unfold dynInitSpace dynInitArraysWords
    dsimp only
    wr_set cap := dynCap M k n
    wr_set x1 := compileWitHeapNeed (dynEllAut k) numColors φ
    wr_set x2 := cap * dynBagCap k
    wr_set x3 := cap * (dynBagCap k * dynBagCap k)
    wr_set x4 := cap * dynScl k
    wr_set x5 := cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x6 := treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      (witnessDTA (dynEllAut k) numColors φ).numStates *
      (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x7 := dynInitScrSize M k n
    clear_value cap x1 x2 x3 x4 x5 x6 x7
    wr_omega
  have h2 : dynCap M k n * (dynBagCap k * dynBagCap k) +
      dynCap M k n * dynScl k +
      dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      2 * leanSmallClosureC k * dynCap M k n +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates +
      clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
      witEvalScrWords (dynEllAut k) + n + 256 ≤
      dynInitWsExtra M k numColors φ n 0 := by
    unfold dynInitWsExtra dynOpsWsBound
    dsimp only
    have hcCl_le : 2 * leanSmallClosureC k * dynCap M k n ≤
        2 * leanSmallClosureC k * (dynCap M k n + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_set cap := dynCap M k n
    wr_set x1 := cap * (dynBagCap k * dynBagCap k)
    wr_set x2 := cap * dynScl k
    wr_set x3 := cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x4 := 2 * leanSmallClosureC k * cap
    wr_set x5 := 2 * leanSmallClosureC k * (cap + 1)
    wr_set x6 := treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      (witnessDTA (dynEllAut k) numColors φ).numStates *
      (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x7 := clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)
    wr_set x8 := witEvalScrWords (dynEllAut k)
    wr_set x9 := compileWitWsNeed (dynEllAut k) numColors φ
    wr_set x10 := 2 ^ numColors
    wr_set x11 := 3 ^ dynBagCap k
    wr_set x12 := (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x13 := leanHeightLimitLin M k n
    wr_set x14 := leanHeightStepCLin M k n
    wr_set x15 := leanRefinePotConst M k (leanSmallClosureC k)
    wr_set x16 := dynBagCap k
    clear_value cap x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    wr_linarith [Nat.zero_le (2 ^ numColors)]
  have hexp : dynCap M k n * (dynBagCap k * dynBagCap k + dynScl k +
        dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
        2 * leanSmallClosureC k + 8) =
      dynCap M k n * (dynBagCap k * dynBagCap k) +
      dynCap M k n * dynScl k +
      dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      2 * leanSmallClosureC k * dynCap M k n + 8 * dynCap M k n := by ring
  unfold dynStrengthenWordBound dynWsNeed
  dsimp only
  wr_linarith

private lemma dynAddEdge_overhead_le_step {M k numColors K_fast K : ℕ}
    (φ : MSO2Formula numColors) (n : ℕ) (hK : 8 * K_fast + 100 ≤ K) :
    K_fast * dynDelEdgeCost M k numColors φ n + 100 ≤
      K * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n) := by
  have hdel := dynDelEdgeCost_le_unit_mul_stepBound M k numColors φ n
  have hu1 : 1 ≤ dynAddEdgeUnit M k numColors φ := by
    rw [dynAddEdgeUnit_def]; exact refRefineUnit_pos _ _ _
  have hsb1 : 1 ≤ dynAddEdgeStepBound M k n := by
    unfold dynAddEdgeStepBound; dsimp only
    have hH : 1 ≤ leanHeightLimitLin M k n :=
      le_trans (by wr_omega : 1 ≤ leanHeightStepCLin M k n + 1) (le_max_right _ _)
    wr_omega
  wr_set U := dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n
  have hU1 : 1 ≤ U := Nat.mul_pos hu1 hsb1
  have h1 : K_fast * dynDelEdgeCost M k numColors φ n ≤ 8 * K_fast * U := by
    calc K_fast * dynDelEdgeCost M k numColors φ n
        ≤ K_fast * (8 * U) := Nat.mul_le_mul_left K_fast hdel
      _ = 8 * K_fast * U := by ring
  have h2 : 100 ≤ 100 * U := Nat.le_mul_of_pos_right 100 hU1
  have h3 : (8 * K_fast + 100) * U ≤ K * U := Nat.mul_le_mul_right U hK
  have h4 : (8 * K_fast + 100) * U = 8 * K_fast * U + 100 * U := by ring
  wr_omega

private lemma ret_split_credits {H P : Assn} {c_total c_out : ℤ}
    (hH : H * $ c_out ≤ P) (hsurp : c_out ≤ c_total) :
    $ c_total * H ≤ P * Assn.gc := by
  rw [Assn.credits_sub c_total c_out, show ($ c_out * $ (c_total - c_out)) * H =
      (H * $ c_out) * $ (c_total - c_out) by ac_rfl]
  exact Assn.mul_le_mul_of_le hH (Assn.credits_le_gc (by wr_omega))

/-- Specialization of `dynStrengthenSpec` fixing `(b, pScr, a, nid)` in `pre` so `sep_step from`
matches the exact heap atoms directly without existential guessing. -/
private noncomputable def dynStrengthenAtSpec (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ)
    (b pScr : ℕ) (a : DynTDArrays) :
    Spec (Σ d : DynStrengthenIn, Fin d.m → ℕ) where
  pre := fun ⟨d, nid⟩ args =>
    let Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates
    ⌜args = [b, d.u, d.v, pScr] ∧
      DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
      d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
      TreewidthAtMost (d.s.addEdge d.hu d.hv d.huv).adj (Finset.range d.s.n) d.k ∧
      C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
      dynScrZeroWords d.hdr + dynStrengthenScrWords d.M d.k d.s.n ≤ d.hdr.scrSize ∧
      pScr + d.hdr.scrSize < 2 ^ ws ∧
      pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws ∧
      dynStrengthenWordBound d.M d.k d.numColors Q d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap b d.hdr a d.s d.φ *
    Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
    Assn.block (pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)
  post := fun ⟨d, _⟩ args r => (dynStrengthenSpec ws C C' K).post d args r

private lemma dynStrengthenAt_meets {ws : ℕ} {prog : Program} {strP : ℕ} {C : ℕ → ℕ} {C' K : ℕ}
    {b pScr : ℕ} {a : DynTDArrays}
    (h : Meets ws prog strP ((dynStrengthenSpec ws C C' K).withCost fun d _ => K * d.credits)) :
    Meets ws prog strP ((dynStrengthenAtSpec ws C C' K b pScr a).withCost
      fun d _ => K * d.1.credits) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨d, nid⟩ args =>
    (ht d args).conseq (fun ρ => ?_) (fun o ρ => Assn.le_mul_gc _)⟩
  simp only [Spec.withCost, dynStrengthenAtSpec, dynStrengthenSpec]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le ?_ le_rfl))
    (Assn.le_mul_gc _)
  refine Assn.le_iSup_of b ?_
  refine Assn.le_iSup_of pScr ?_
  refine Assn.le_iSup_of a ?_
  exact Assn.le_iSup_of nid le_rfl

/-- Specialization of `dynImproveHeightSpec` fixing `(b, a, nid)` in `pre`. -/
private noncomputable def dynImproveHeightAtSpec (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ)
    (b : ℕ) (a : DynTDArrays) :
    Spec (Σ d : DynImproveIn, Fin d.m → ℕ) where
  pre := fun ⟨d, nid⟩ args =>
    ⌜args = [b, d.hdr.pScr] ∧
      DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
      d.s.HasTreewidthAtMost d.k ∧
      C (d.k + 2) + C' * (d.k + 1) ≤ d.M ∧
      C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
      d.hdr.scrSize = dynInitScrSize d.M d.k d.s.n ∧
      b + dynWsNeed d.M d.k d.numColors d.φ d.s.n < 2 ^ ws ∧
      d.hdr.pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap b d.hdr a d.s d.φ *
    Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
    Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)
  post := fun ⟨d, _⟩ args r => (dynImproveHeightSpec ws C C' K).post d args r

private lemma dynImproveHeightAt_meets {ws : ℕ} {prog : Program} {ihP : ℕ} {C : ℕ → ℕ} {C' K : ℕ}
    {b : ℕ} {a : DynTDArrays}
    (h : Meets ws prog ihP ((dynImproveHeightSpec ws C C' K).withCost fun d _ => K * d.credits)) :
    Meets ws prog ihP ((dynImproveHeightAtSpec ws C C' K b a).withCost
      fun d _ => K * d.1.credits) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨d, nid⟩ args =>
    (ht d args).conseq (fun ρ => ?_) (fun o ρ => Assn.le_mul_gc _)⟩
  simp only [Spec.withCost, dynImproveHeightAtSpec, dynImproveHeightSpec]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le ?_ le_rfl))
    (Assn.le_mul_gc _)
  refine Assn.le_iSup_of b ?_
  refine Assn.le_iSup_of a ?_
  exact Assn.le_iSup_of nid le_rfl

end DynAddEdgeHelpers

/-! ## Section 3: Main Verification Theorems (`dynAddEdge_meets`) -/

section DynAddEdgeProof

set_option maxHeartbeats 800000 in
/-- **Main verification theorem for `dynAddEdge`:** given verified callees `dynAddEdgeFast`,
`dynStrengthen`, and `dynImproveHeight` (by their specs) and `dynLinearFactor C C' k ≤ M`,
for every `K ≥ max K₁ (max K₂ (8 * K_fast + 100))`, `dynAddEdge` meets `dynAddEdgeOpSpec`
with amortized cost `K * dynAddEdgeAmortWork M k numColors φ d.s.n`. -/
theorem dynAddEdge_meets {ws M k numColors : ℕ} {C : ℕ → ℕ} {C' : ℕ}
    (φ : MSO2Formula numColors)
    {prog : Program} {f fastP strP ihP K_fast K₁ K₂ : ℕ}
    (hLean : dynLinearFactor C C' k ≤ M)
    (hp : prog.procs[f]? = some (dynAddEdge fastP strP ihP))
    (hfast : Meets ws prog fastP ((dynAddEdgeFastOpSpec ws M k numColors φ).withCost
      fun d _ => K_fast * dynDelEdgeCost M k numColors φ d.s.n))
    (hstr : Meets ws prog strP ((dynStrengthenSpec ws C C' K₁).withCost
      fun d _ => K₁ * d.credits))
    (hih : Meets ws prog ihP ((dynImproveHeightSpec ws C C' K₂).withCost
      fun d _ => K₂ * d.credits))
    {K : ℕ} (hK : max K₁ (max K₂ (8 * K_fast + 100)) ≤ K) :
    Meets ws prog f ((dynAddEdgeOpSpec ws M k numColors φ K).withCost fun d _ =>
      K * dynAddEdgeAmortWork M k numColors φ d.s.n) := by
  have hM1 : 1 ≤ M := by unfold dynLinearFactor at hLean; wr_omega
  have hLean1 : C (k + 2) + C' * (k + 1) ≤ M := by unfold dynLinearFactor at hLean; wr_omega
  have hLean2 : C (2 * k + 3) + C' * (2 * k + 2) ≤ M := by unfold dynLinearFactor at hLean; wr_omega
  have hstrK : Meets ws prog strP ((dynStrengthenSpec ws C C' K).withCost
      fun d _ => K * d.credits) := dynStrengthenSpec_mono hstr (by wr_omega)
  have hihK : Meets ws prog ihP ((dynImproveHeightSpec ws C C' K).withCost
      fun d _ => K * d.credits) := dynImproveHeightSpec_mono hih (by wr_omega)
  clear hstr hih
  sep_enter d with hb htw hnotedge htw_add hvalid hm_lt hht_lt hscr hend hws
  have hu : d.u < d.s.n := d.hu
  have hv : d.v < d.s.n := d.hv
  have hne : d.u ≠ d.v := d.hne
  obtain ⟨hn, -, -, -, -, -, hcap, -, -, -, -, -, -, -⟩ := hvalid.params
  -- Call 1: `dynAddEdgeFast(b, u, v)`
  let fastIn : DynAddEdgeFastIn numColors := {
    m := d.m, hp := d.hp, b := d.b, h := d.h, a := d.a, s := d.s,
    D := d.D, nid := d.nid, u := d.u, v := d.v,
    hu := d.hu, hv := d.hv, hne := d.hne }
  have hfast_scr : dynScrZeroWords fastIn.h + dynDelEdgeScrWords M k fastIn.s.n ≤ fastIn.h.scrSize := by
    dsimp only [fastIn]; rw [hscr]
    exact dynScrZeroWords_add_delEdgeScr_le_initScrSize hn hcap
  have hfast_ws : fastIn.hp + dynOpsWsBound M k numColors φ fastIn.s.n < 2 ^ ws := by
    have := dynOpsWsBound_le_dynWsNeed M k numColors φ d.s.n
    dsimp only [fastIn]; wr_omega
  sep_step from fastIn
  clear hfast_scr hfast_ws
  rcases h with ⟨hdone1, -, hfix1, hval1, hD1_eq, hm1_lt, hht1_lt⟩ | ⟨hdone0, -, hh1, ha1, hD1⟩
  · -- Case 1: `dynAddEdgeFast` returned `done = 1` (shared-bag fast path succeeded)
    sep_step
    have hcost_Z :
        ((K_fast * dynDelEdgeCost M k numColors φ d.s.n : ℕ) : ℤ) + 100 ≤
        ((K * dynAddEdgeAmortWork M k numColors φ d.s.n : ℕ) : ℤ) := by
      have h1 := dynAddEdge_overhead_le_step (M := M) (k := k) (K_fast := K_fast) (K := K)
        φ d.s.n (by wr_omega)
      have h2 : K * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k d.s.n) ≤
          K * dynAddEdgeAmortWork M k numColors φ d.s.n := by
        unfold dynAddEdgeAmortWork
        exact Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ (by wr_omega))
      exact_mod_cast le_trans h1 h2
    apply SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of d.m (Assn.le_iSup_of h' (Assn.le_iSup_of a'
        (Assn.le_iSup_of D' (Assn.le_iSup_of d.nid le_rfl))))) le_rfl)
    refine ret_split_credits (c_out := ((K * (dynAddEdgeUnit M k numColors φ *
        tdPotential (leanDynWidth k) D'.toRootedTD) : ℕ) : ℤ)) ?_ ?_
    · rw [mul_assoc, mul_assoc, mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, hfix1, hval1, hm1_lt, hht1_lt⟩ (le_of_eq ?_)
      simp only [hdone1, ↓reduceIte]
      dsimp only [fastIn, List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
    · rw [hD1_eq]
      dsimp only [fastIn, Expr.size]
      push_cast at hcost_Z ⊢
      wr_linarith only [hcost_Z]
  · -- Case 2: `dynAddEdgeFast` returned `done = 0` (slow path: `dynStrengthen` + `dynImproveHeight`)
    sep_step
    subst hh1; subst ha1; subst hD1
    have hdone_ne1 : done ≠ 1 := by wr_omega
    sep_apply (show DynTDCoreHeap d.b d.h d.a
        (if done = 1 then d.s.addEdge d.hu d.hv d.hne else d.s) φ =
        DynTDCoreHeap d.b d.h d.a d.s φ by rw [hdone0]; simp)
    -- Load `pScr := mem[b + 33]`
    have hb_end : d.b + 36 ≤ 2 ^ ws := by
      have h36 : 36 ≤ dynWsNeed M k numColors φ d.s.n := by
        unfold dynWsNeed dynInitSpace; dsimp only; wr_omega
      wr_omega
    have htoList_len : d.h.toList.length = 36 := d.h.toList_length
    sep_apply (dynAddFastHeap_hdr_split d.b d.h d.a d.s φ)
    sep_step
    have hpScr1 : pScr = d.h.pScr := hpScr; subst hpScr1
    sep_apply (dynAddFastHeap_hdr_split d.b d.h d.a d.s φ).symm
    -- Call 2: `dynStrengthen(b, u, v, pScr)`
    let strIn : DynStrengthenIn := {
      numColors := numColors, φ := φ, s := d.s, M := M, k := k,
      m := d.m, D := d.D, hdr := d.h, u := d.u, v := d.v,
      hu := d.hu, hv := d.hv, huv := d.hne }
    have hstrAt := dynStrengthenAt_meets (b := d.b) (pScr := d.h.pScr) (a := d.a) hstrK
    have hstr_tw : TreewidthAtMost (strIn.s.addEdge strIn.hu strIn.hv strIn.huv).adj
        (Finset.range strIn.s.n) strIn.k := dynImproveHasTreewidthAtMost_to_tw htw_add
    have hstr_scr : dynScrZeroWords strIn.hdr + dynStrengthenScrWords strIn.M strIn.k strIn.s.n ≤
        strIn.hdr.scrSize :=
      dynScrZeroWords_add_strengthenScr_le_initScrSize hM1 hn hcap hscr
    have hstr_pScr_ws : d.h.pScr + strIn.hdr.scrSize < 2 ^ ws := by
      have := dynInitSpace_le_dynWsNeed M k numColors φ d.s.n
      dsimp only [strIn]; wr_omega
    have hstr_ref_ws : d.h.pScr + dynScrZeroWords strIn.hdr +
        refRefineWordBound strIn.M strIn.k strIn.s.n < 2 ^ ws :=
      dynRep_refRefine_ws_of_scrSize hM1 hn hcap hscr hws hend
    have hstr_wb : dynStrengthenWordBound strIn.M strIn.k strIn.numColors
        (witnessDTA (dynEllAut strIn.k) strIn.numColors strIn.φ).numStates strIn.s.n < 2 ^ ws := by
      have := dynStrengthenWordBound_le_dynWsNeed M k numColors φ d.s.n
      dsimp only [strIn]; wr_omega
    sep_step from (⟨strIn, d.nid⟩ : Σ d' : DynStrengthenIn, Fin d'.m → ℕ)
    clear hstrAt hstr_tw hstr_scr hstr_pScr_ws hstr_ref_ws hstr_wb
    -- Extract post of `dynStrengthen` (`h'`, `a'`, `m'`, `D'`, `nid'`, `h_1`, `h_2`, `h_3`)
    have hfix2 : h'.FixedEq d.h := h_1
    have hval2 : DynTDCoreValid M k φ h' a' (d.s.addEdge d.hu d.hv d.hne) D' nid' := h_2
    clear h_1 h_2 h_3
    obtain ⟨hpScr_h2, hscr_h2, hn_h2, hcap_h2⟩ := dynHdr_fixedEq_fields hfix2
    -- Call 3: `dynImproveHeight(b, pScr)`
    let s' := d.s.addEdge d.hu d.hv d.hne
    let ihIn : DynImproveIn := {
      numColors := numColors, m := m', M := M, k := k,
      φ := φ, s := s', D := D', hdr := h' }
    have hihAt := dynImproveHeightAt_meets (b := d.b) (a := a') hihK
    have hih_scr : ihIn.hdr.scrSize = dynInitScrSize ihIn.M ihIn.k ihIn.s.n := by
      dsimp only [ihIn, s']; rw [hscr_h2]; exact hscr
    have hih_ws : d.b + dynWsNeed ihIn.M ihIn.k ihIn.numColors ihIn.φ ihIn.s.n < 2 ^ ws := by
      dsimp only [ihIn, s']; rw [hb]; exact hws
    have hih_ref_ws : ihIn.hdr.pScr + dynScrZeroWords ihIn.hdr +
        refRefineWordBound ihIn.M ihIn.k ihIn.s.n < 2 ^ ws := by
      dsimp only [ihIn, s']
      exact dynRep_refRefine_ws_of_scrSize hM1 (hn_h2.trans hn) (hcap_h2.trans hcap)
        (hscr_h2.trans hscr) hws (by rw [hpScr_h2, hscr_h2]; exact hend)
    sep_apply (show Assn.list d.h.pScr (List.replicate (dynScrZeroWords h') 0) =
        Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) by rw [hpScr_h2])
    sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') =
        Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') by rw [hpScr_h2])
    have hpScr_arg_eq : d.h.pScr = ihIn.hdr.pScr := hpScr_h2.symm
    sep_step from (⟨ihIn, nid'⟩ : Σ d' : DynImproveIn, Fin d'.m → ℕ)
    clear hihAt hih_scr hih_ws hih_ref_ws
    -- Extract post of `dynImproveHeight`
    have hfix_final : h'_1.FixedEq d.h := dynHdr_fixedEq_trans h_2 hfix2
    have hstr_unit : strIn.unit = dynAddEdgeUnit M k numColors φ := by
      rw [DynStrengthenIn.unit, dynAddEdgeUnit]
    have hih_unit : ihIn.unit = dynAddEdgeUnit M k numColors φ := by
      rw [DynImproveIn.unit, dynAddEdgeUnit]
    have hcost_Z :
        ((K_fast * dynDelEdgeCost M k numColors φ d.s.n : ℕ) : ℤ) + 100 ≤
        ((K * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k d.s.n) : ℕ) : ℤ) := by
      exact_mod_cast dynAddEdge_overhead_le_step (M := M) (k := k) (K_fast := K_fast) (K := K)
        φ d.s.n (by wr_omega)
    apply SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of m'_1 (Assn.le_iSup_of h'_1 (Assn.le_iSup_of a'_1
        (Assn.le_iSup_of D'_1 (Assn.le_iSup_of nid'_1 le_rfl))))) le_rfl)
    refine ret_split_credits (c_out := ((K * (dynAddEdgeUnit M k numColors φ *
        tdPotential (leanDynWidth k) D'_1.toRootedTD) : ℕ) : ℤ)) ?_ ?_
    · rw [mul_assoc, mul_assoc, mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, hfix_final, h_3, h_4, h_5⟩ (le_of_eq ?_)
      dsimp only [fastIn, strIn, ihIn, s', List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
    · unfold dynAddEdgeAmortWork DynStrengthenIn.credits DynImproveIn.credits
      rw [hstr_unit, hih_unit]
      dsimp only [fastIn, strIn, ihIn, s', Expr.size]
      push_cast at hcost_Z ⊢
      wr_linarith only [hcost_Z]

end DynAddEdgeProof

end MinorDecomp.Dyn
