module

public import MinorDecomp.Dyn.WramImproveHeightRefine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified `dynImproveHeight` Driver (`[Dyn2023, §6, Lemma 6.1]`)

Implements and verifies the top-level dynamic height-improvement loop `dynImproveHeight`
(`args = [b, pScr]`). While `mLive ≥ shrinkT` or `height[root] ≥ heightL`, it dispatches to
`dynImproveUnbalRefine` when `mLive < shrinkT` (height refinement) and to `dynShrink` otherwise
(linear-time rebuild), restoring both steady-state thresholds in amortized
`O_{M, k, numColors, |φ|}(Φ(D) - Φ(D') + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section DynImproveMain

/-- Main dynamic height-improvement procedure (`args = [b, pScr]`, `[Dyn2023, §6, Lemma 6.1]`):
loops while `mLive ≥ shrinkT` or `height[root] ≥ heightL`, calling `unbalRefP` when
`mLive < shrinkT` (height refinement) and `shrinkP` otherwise (linear-time rebuild). -/
wram_def dynImproveHeight (shrinkP unbalRefP : ℕ) (b, pScr) {
  shrinkT := mem[b + 9]
  heightL := mem[b + 10]
  pHeight := mem[b + 22]
  done := 0
  while done == 0 {
    m := mem[b + 7]
    root := mem[b + 8]
    h := mem[pHeight + root]
    if m < shrinkT {
      if h < heightL {
        done := 1
      } else {
        _r := unbalRefP(b, pScr)
      }
    } else {
      _r := shrinkP(b, pScr)
    }
  }
  return 0
}

private structure DynImpState where
  m : ℕ
  h : DynHdr
  a : DynTDArrays
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ
  done : ℕ
  mReg : ℕ
  rReg : ℕ
  hReg : ℕ
  retReg : ℕ

private def DynImpMainInv (d : DynImproveIn) (st : DynImpState) : Prop :=
  st.h.FixedEq d.hdr ∧
  DynTDCoreValid d.M d.k d.φ st.h st.a d.s st.D st.nid ∧
  tdPotential (leanDynWidth d.k) st.D.toRootedTD ≤
    tdPotential (leanDynWidth d.k) d.D.toRootedTD ∧
  st.done ≤ 1 ∧
  (st.done = 1 →
    st.m < leanShrinkThreshLin d.M d.k d.s.n ∧
    st.D.tree.height st.D.tree.root < leanHeightLimitLin d.M d.k d.s.n)

set_option maxHeartbeats 800000 in
/-- **Verification of `dynImproveHeight`** (`[Dyn2023, §6, Lemma 6.1]`):
restores `m' < leanShrinkThreshLin` and `height(root) < leanHeightLimitLin` in amortized
`O_{M, k, numColors, |φ|}(Φ(D) - Φ(D') + 1)` time. The constant `K₀ = max K_u (K_sh + 300)`
depends only on the callee constants `K_u` and `K_sh`, independent of `ws`, `prog`, or `d`. -/
theorem dynImproveHeight_meets {ws : ℕ} {prog : Program} {f shrinkP unbalRefP : ℕ}
    {C : ℕ → ℕ} {C' K_sh K_u : ℕ}
    (hf : prog.procs[f]? = some (dynImproveHeight shrinkP unbalRefP))
    (hshr : Meets ws prog shrinkP ((dynShrinkSpec ws C C').withCost fun d _ =>
      K_sh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (huref : ∀ K ≥ K_u,
      Meets ws prog unbalRefP ((dynImproveUnbalRefineSpec ws C C' K 200).withCost fun d _ =>
        K * (d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD))) :
    ∀ K ≥ max K_u (K_sh + 300),
      Meets ws prog f ((dynImproveHeightSpec ws C C' K).withCost fun d _ => K * d.credits) := by
  intro K hK
  have hK_u : K_u ≤ K := le_trans (le_max_left _ _) hK
  have hK_sh : K_sh + 300 ≤ K := le_trans (le_max_right _ _) hK
  have hK_sh200 : K_sh + 200 ≤ K := by wr_linarith [hK_sh]
  have hurefK := huref K hK_u
  sep_enter d with hv htw hC1 hC2 hscr_eq hws hpScr_ws
  have hM : 1 ≤ d.M := hv.one_le_M
  have hn_eq : d.hdr.n = d.s.n := hv.params.1
  have hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n := hv.params.2.2.2.2.2.2.1
  have hshT_eq : d.hdr.shrinkT = leanShrinkThreshLin d.M d.k d.s.n := hv.params.2.2.2.2.2.2.2.1
  have hhL_eq : d.hdr.heightL = leanHeightLimitLin d.M d.k d.s.n := hv.params.2.2.2.2.2.2.2.2.1
  have hlay := dynImprove_scr_layout hM hn_eq hcap_eq hscr_eq
  have hwsB := dynImprove_ws_bounds hM hn_eq hcap_eq hscr_eq hws hpScr_ws
  have hb36 : b + 36 < 2 ^ ws := hwsB.1
  have hpScr_sh_ws : d.hdr.pScr + dynShrinkScrWords d.M d.k d.s.n + 256 < 2 ^ ws := hwsB.2.1
  have hsh_wb_ws : dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws := hwsB.2.2.1
  have hz_le_sh : dynScrZeroWords d.hdr ≤ dynShrinkScrWords d.M d.k d.s.n := by
    unfold dynScrZeroWords dynShrinkScrWords dynShrinkLeanNeed
    dsimp only
    rw [hn_eq, hcap_eq]
    have hM1 : d.s.n + 1 ≤ d.M * (d.s.n + 1) := Nat.le_mul_of_pos_left _ hM
    wr_omega
  have hsh_le_scr : dynShrinkScrWords d.M d.k d.s.n ≤ d.hdr.scrSize := hlay.2.1
  have hu1 : 1 ≤ d.unit := d.one_le_unit
  have hcred_split : d.credits = d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD + d.unit := by
    unfold DynImproveIn.credits; ring
  have hK_unit : 300 ≤ K * d.unit := by
    calc 300 ≤ K := by wr_linarith [hK_sh]
      _ ≤ K * d.unit := Nat.le_mul_of_pos_right K hu1
  have hBig : Unit →
      d.s.HasTreewidthAtMost d.k ∧
      C (d.k + 2) + C' * (d.k + 1) ≤ d.M ∧
      C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
      d.hdr.scrSize = dynInitScrSize d.M d.k d.s.n ∧
      b + dynWsNeed d.M d.k d.numColors d.φ d.s.n < 2 ^ ws ∧
      d.hdr.pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws ∧
      d.hdr.pScr + dynShrinkScrWords d.M d.k d.s.n + 256 < 2 ^ ws ∧
      dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws ∧
      dynScrZeroWords d.hdr ≤ dynShrinkScrWords d.M d.k d.s.n ∧
      dynShrinkScrWords d.M d.k d.s.n ≤ d.hdr.scrSize :=
    fun () => ⟨htw, hC1, hC2, hscr_eq, hws, hpScr_ws, hpScr_sh_ws, hsh_wb_ws, hz_le_sh, hsh_le_scr⟩
  clear htw hC1 hC2 hscr_eq hws hpScr_ws hpScr_sh_ws hsh_wb_ws hlay hwsB hz_le_sh hsh_le_scr
    hcap_eq hn_eq
  sep_apply (dynImproveCoreHeap_splitH b d.hdr a d.s d.φ)
  sep_words
  have hlen36 : d.hdr.toList.length = 36 := d.hdr.toList_length
  have h0_ws : 0 < 2 ^ ws := Nat.two_pow_pos ws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- shrinkT := mem[b + 9]
  sep_step -- heightL := mem[b + 10]
  sep_step -- pHeight := mem[b + 22]
  rw [dynHdr_get_9] at hshrinkT; rw [dynHdr_get_10] at hheightL; rw [dynHdr_get_22] at hpHeight
  subst hshrinkT hheightL hpHeight
  sep_step -- done := 0
  sep_apply (dynImproveCoreHeap_splitH b d.hdr a d.s d.φ).symm
  wr_set initSt : DynImpState := ⟨d.m, d.hdr, a, d.D, nid, 0, 0, 0, 0, 0⟩
  sep_while (fun st : DynImpState =>
    (⟨[b, d.hdr.pScr, d.hdr.shrinkT, d.hdr.heightL, d.hdr.pHeight,
       st.done, st.mReg, st.rReg, st.hReg, st.retReg],
      DynImpMainInv d st,
      ((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) +
        80 * (1 - (st.done : ℤ)) + 20,
      [DynTDCoreHeap b st.h st.a d.s d.φ,
       Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0),
       Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)]⟩ : SInv))
    (fun st => 2 * tdPotential (leanDynWidth d.k) st.D.toRootedTD + (1 - st.done))
    from initSt
    with st
  · -- Loop body (`st.done = 0`)
    unfold DynImpMainInv at hinv
    rcases hinv with ⟨hfix, hv_st, hpot_le, hdone_le, _⟩
    have hdone0 : st.done = 0 := hcond
    have hpH_eq : st.h.pHeight = d.hdr.pHeight := dynImproveFixed_pHeight hfix
    have hz_eq : dynScrZeroWords st.h = dynScrZeroWords d.hdr := dynImproveScrZero_of_fixed hfix
    obtain ⟨hpScr_eq, hscrSz_eq⟩ := dynImproveFixed_pScr_scrSize hfix
    have hst_len36 : st.h.toList.length = 36 := st.h.toList_length
    have hmLive_eq : st.h.mLive = st.m := hv_st.mLive_eq
    have hroot_eq : st.h.root = st.nid st.D.tree.root := hv_st.clRep.root_eq
    have hroot_lt : st.h.root < st.a.height.length := by
      have h2 : st.nid st.D.tree.root < st.h.cap := hv_st.clRep.nid_lt st.D.tree.root
      have h3 : st.a.height.length = st.h.cap := hv_st.clRep.wellSized.2.2.2.2.2.2.2.1
      wr_omega
    have hH_val : st.a.height[st.h.root]'hroot_lt = st.D.tree.height st.D.tree.root := by
      have h1 : st.a.height[st.h.root]'hroot_lt = st.a.height.getD st.h.root 0 :=
        (List.getD_eq_getElem st.a.height 0 hroot_lt).symm
      rw [h1, hroot_eq]
      exact hv_st.clRep.height_eq st.D.tree.root
    sep_apply (dynImproveCoreHeap_splitH b st.h st.a d.s d.φ)
    sep_words
    have hpH_root_ws : d.hdr.pHeight + st.h.root < 2 ^ ws := by
      have hne : st.a.height ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hle : st.h.pHeight + st.a.height.length ≤ 2 ^ ws :=
        ‹st.a.height ≠ [] → st.h.pHeight + st.a.height.length ≤ 2 ^ ws› hne
      rw [hpH_eq] at hle; wr_omega
    sep_step -- m := mem[b + 7]
    sep_step -- root := mem[b + 8]
    rw [dynHdr_get_7] at hm; rw [dynHdr_get_8] at hroot
    subst hm hroot
    sep_apply (show Assn.list st.h.pHeight st.a.height = Assn.list d.hdr.pHeight st.a.height by
      rw [hpH_eq])
    sep_step -- h := mem[pHeight + root]
    rw [hH_val] at hh; subst hh
    sep_apply (show Assn.list d.hdr.pHeight st.a.height = Assn.list st.h.pHeight st.a.height by
      rw [hpH_eq])
    sep_apply (dynImproveCoreHeap_splitH b st.h st.a d.s d.φ).symm
    rw [hmLive_eq]
    sep_step -- if m < shrinkT
    · -- Branch `st.m < d.hdr.shrinkT`
      have hm_lt : st.m < leanShrinkThreshLin d.M d.k d.s.n := by rwa [← hshT_eq]
      sep_step -- if h < heightL
      · -- Subbranch `height(root) < heightL`: `done := 1` via `SE.assign`
        have hh_lt : st.D.tree.height st.D.tree.root < leanHeightLimitLin d.M d.k d.s.n := by
          rwa [← hhL_eq]
        wr_set st1 : DynImpState :=
          ⟨st.m, st.h, st.a, st.D, st.nid, 1, st.m, st.h.root, st.D.tree.height st.D.tree.root, st.retReg⟩
        have hinv1 : DynImpMainInv d st1 := by
          unfold DynImpMainInv; dsimp only [st1]
          exact ⟨hfix, hv_st, hpot_le, le_rfl, fun _ => ⟨hm_lt, hh_lt⟩⟩
        have hmeas1 : 2 * tdPotential (leanDynWidth d.k) st.D.toRootedTD + (1 - 1) <
            2 * tdPotential (leanDynWidth d.k) st.D.toRootedTD + (1 - st.done) := by
          rw [hdone0]; wr_omega
        refine SE.assign (EvalsTo.const h1_ws) (by simp) rfl rfl rfl ?_
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le st1 le_rfl) le_rfl)
        simp only [List.set_cons_succ, List.set_cons_zero]
        dsimp only [st1]
        rw [dynImprove_pure_mul_of_true hmeas1,
          dynImprove_pure_mul_of_true (⟨rfl, hinv1⟩ : _ ∧ DynImpMainInv d st1)]
        refine dynImprove_credits_gc ?_
        rw [hdone0]; dsimp only [Expr.size]; push_cast; wr_omega
      · -- Subbranch `heightL ≤ height(root)`: `_r := unbalRefP(b, pScr)` via `SE.call`
        have hh_ge : leanHeightLimitLin d.M d.k d.s.n ≤ st.D.tree.height st.D.tree.root := by
          rw [← hhL_eq]; wr_omega
        wr_set dCur : DynImproveIn := ⟨d.numColors, st.m, d.M, d.k, d.φ, d.s, st.D, st.h⟩
        have hdCur_unit : dCur.unit = d.unit := by rw [DynImproveIn.unit, DynImproveIn.unit]
        refine SE.call hurefK dCur (Hs₁ := []) (c₁ := 80 * (1 - (st.done : ℤ)) + 20 - 30)
            (vs := [b, d.hdr.pScr])
            (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl) EvalsArgs.nil))
            ?_ (by simp) rfl fun v => ?_
        · simp only [Spec.withCost, dynImproveUnbalRefineSpec, List.prod_cons, List.prod_nil, mul_one]
          refine le_trans ?_ (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (le_iSup_of_le b (le_iSup_of_le st.a (le_iSup_of_le st.nid le_rfl))) le_rfl) le_rfl)
          have hPreP : [b, d.hdr.pScr] = [b, dCur.hdr.pScr] ∧
              DynTDCoreValid dCur.M dCur.k dCur.φ dCur.hdr st.a dCur.s dCur.D st.nid ∧
              dCur.s.HasTreewidthAtMost dCur.k ∧
              C (2 * dCur.k + 3) + C' * (2 * dCur.k + 2) ≤ dCur.M ∧
              dCur.hdr.scrSize = dynInitScrSize dCur.M dCur.k dCur.s.n ∧
              b + dynWsNeed dCur.M dCur.k dCur.numColors dCur.φ dCur.s.n < 2 ^ ws ∧
              dCur.hdr.pScr + dynScrZeroWords dCur.hdr + refRefineWordBound dCur.M dCur.k dCur.s.n < 2 ^ ws ∧
              dCur.m < leanShrinkThreshLin dCur.M dCur.k dCur.s.n ∧
              leanHeightLimitLin dCur.M dCur.k dCur.s.n ≤ dCur.D.tree.height dCur.D.tree.root := by
            obtain ⟨htw', -, hC2', hscr_eq', hws', hpScr_ws', -, -, -, -⟩ := hBig ()
            dsimp only [dCur]
            exact ⟨by rw [hpScr_eq], hv_st, htw', hC2', hscrSz_eq.trans hscr_eq', hws',
              by rw [hpScr_eq, hz_eq]; exact hpScr_ws', hm_lt, hh_ge⟩
          rw [dynImprove_pure_mul_of_true hPreP]
          rw [show dCur.hdr = st.h from rfl, show dCur.s = d.s from rfl, show dCur.φ = d.φ from rfl,
            show dCur.k = d.k from rfl, show dCur.D = st.D from rfl,
            hpScr_eq, hz_eq, hscrSz_eq, hdCur_unit]
          rw [show ((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) +
                80 * (1 - (st.done : ℤ)) + 20 - 30 =
              ((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) +
                (80 * (1 - (st.done : ℤ)) + 20 - 30) by ring,
            Assn.credits_add]
          generalize DynTDCoreHeap b st.h st.a d.s d.φ = Hcore
          exact le_of_eq (by ac_rfl)
        · simp only [Spec.withCost, dynImproveUnbalRefineSpec, List.nil_append, List.prod_cons,
            List.prod_nil, mul_one, Assn.mul_iSup]
          refine iSup_le fun b₁ => iSup_le fun h' => iSup_le fun a' => iSup_le fun m' =>
            iSup_le fun D' => iSup_le fun nid' => ?_
          rw [show ∀ (A P B C D E : Assn), A * (P * B * C * D * E) = P * (A * (B * C * D * E)) from
              fun _ _ _ _ _ _ => by ac_rfl, Assn.pure_mul_le]
          rintro ⟨hb_eq, rfl, hfix', hv', hpot_lt'⟩
          dsimp only [dCur] at hfix' hv' hpot_lt'
          have hb1 : b = b₁ := by injection hb_eq
          rcases hb1 with rfl
          have hfix_d : h'.FixedEq d.hdr := dynHdr_fixedEq_trans hfix' hfix
          have hz'_eq : dynScrZeroWords h' = dynScrZeroWords d.hdr := dynImproveScrZero_of_fixed hfix_d
          obtain ⟨hpScr'_eq, hscrSz'_eq⟩ := dynImproveFixed_pScr_scrSize hfix_d
          wr_set st1 : DynImpState :=
            ⟨m', h', a', D', nid', 0, st.m, st.h.root, st.D.tree.height st.D.tree.root, 0⟩
          have hinv1 : DynImpMainInv d st1 := by
            unfold DynImpMainInv; dsimp only [st1]
            exact ⟨hfix_d, hv', by wr_linarith [hpot_lt', hpot_le], by wr_omega, fun h => by simp at h⟩
          have hmeas1 : 2 * tdPotential (leanDynWidth d.k) D'.toRootedTD + (1 - 0) <
              2 * tdPotential (leanDynWidth d.k) st.D.toRootedTD + (1 - st.done) := by
            rw [hdone0]; wr_linarith [hpot_lt']
          refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le st1 le_rfl) le_rfl)
          simp only [List.set_cons_succ, List.set_cons_zero]
          dsimp only [st1]
          rw [dynImprove_pure_mul_of_true hmeas1,
            dynImprove_pure_mul_of_true (⟨by rw [hdone0], hinv1⟩ : _ ∧ DynImpMainInv d st1)]
          rw [show dCur.s = d.s from rfl, show dCur.φ = d.φ from rfl, show dCur.k = d.k from rfl,
            hpScr'_eq, hz'_eq, hscrSz'_eq, hdCur_unit, hdone0]
          have hmerge :
              $ (80 * (1 - ((0 : ℕ) : ℤ)) + 20 - 30 - ↑(argsSize [Expr.reg 0, Expr.reg 1] + 1)) *
                (DynTDCoreHeap b h' a' d.s d.φ *
                  Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
                  Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr) *
                  $ ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) + 200 : ℕ) : ℤ)) =
              $ (80 * (1 - ((0 : ℕ) : ℤ)) + 20 - 30 - ↑(argsSize [Expr.reg 0, Expr.reg 1] + 1) +
                  ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) + 200 : ℕ) : ℤ)) *
                (DynTDCoreHeap b h' a' d.s d.φ *
                  (Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
                    Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr))) := by
            generalize DynTDCoreHeap b h' a' d.s d.φ = Hcore
            rw [Assn.credits_add]; ac_rfl
          rw [hmerge]
          refine dynImprove_credits_gc ?_
          have hsz : argsSize [Expr.reg 0, Expr.reg 1] = 2 := rfl
          rw [hsz]; push_cast; wr_omega
    · -- Branch `shrinkT ≤ st.m`: `_r := shrinkP(b, pScr)` via `SE.call`
      have hm_ge : leanShrinkThreshLin d.M d.k d.s.n ≤ st.m := by rw [← hshT_eq]; wr_omega
      wr_set shIn : DynShrinkIn := ⟨d.numColors, st.m, d.M, d.k, d.φ, d.s, st.D, st.h⟩
      wr_set shCost : ℕ := K_sh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)
      refine SE.call hshr shIn
          (Hs₁ := [Assn.block (d.hdr.pScr + dynShrinkScrWords d.M d.k d.s.n)
            (d.hdr.scrSize - dynShrinkScrWords d.M d.k d.s.n)])
          (c₁ := ((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) +
            80 * (1 - (st.done : ℤ)) + 20 - 26 - (shCost : ℤ))
          (vs := [b, d.hdr.pScr])
          (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl) EvalsArgs.nil))
          ?_ (by simp) rfl fun v => ?_
      · simp only [Spec.withCost, dynShrinkSpec, List.prod_cons, List.prod_nil, mul_one]
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (le_iSup_of_le b (le_iSup_of_le d.hdr.pScr (le_iSup_of_le st.a (le_iSup_of_le st.nid le_rfl))))
            le_rfl) le_rfl)
        obtain ⟨htw', hC1', -, -, -, -, hpScr_sh_ws', hsh_wb_ws', hz_le_sh, hsh_le_scr⟩ := hBig ()
        have hPreP : [b, d.hdr.pScr] = [b, d.hdr.pScr] ∧
            DynTDCoreValid shIn.M shIn.k shIn.φ shIn.hdr st.a shIn.s shIn.D st.nid ∧
            shIn.s.HasTreewidthAtMost shIn.k ∧
            C (shIn.k + 2) + C' * (shIn.k + 1) ≤ shIn.M ∧
            b + 36 < 2 ^ ws ∧
            d.hdr.pScr + dynShrinkScrWords shIn.M shIn.k shIn.s.n + 256 < 2 ^ ws ∧
            dynShrinkWordBound shIn.M shIn.k shIn.numColors shIn.φ shIn.s.n < 2 ^ ws :=
          ⟨rfl, hv_st, htw', hC1', hb36, hpScr_sh_ws', hsh_wb_ws'⟩
        rw [dynImprove_pure_mul_of_true hPreP]
        dsimp only [shIn]
        rw [hz_eq]
        rw [dynImproveScr_split_shrink hz_le_sh hsh_le_scr]
        conv_lhs =>
          rw [show ((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) +
                80 * (1 - (st.done : ℤ)) + 20 - 26 =
              (shCost : ℤ) +
                (((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) +
                  80 * (1 - (st.done : ℤ)) + 20 - 26 - (shCost : ℤ)) by ring,
            Assn.credits_add]
        dsimp only [shCost]
        generalize DynTDCoreHeap b st.h st.a d.s d.φ = Hcore
        exact le_of_eq (by ac_rfl)
      · simp only [Spec.withCost, dynShrinkSpec, List.cons_append, List.nil_append, List.prod_cons,
          List.prod_nil, mul_one, Assn.mul_iSup]
        refine iSup_le fun pH => iSup_le fun pS => iSup_le fun h' => iSup_le fun a' =>
          iSup_le fun ms => iSup_le fun D' => ?_
        rw [show ∀ (A B P C D E : Assn), A * (B * (P * C * D * E)) = P * (A * (B * (C * D * E))) from
            fun _ _ _ _ _ _ => by ac_rfl, Assn.pure_mul_le]
        rintro ⟨harg_eq, rfl, hfix', hv', -, -, h2pot⟩
        dsimp only [shIn] at hfix' hv' h2pot
        have hps : b = pH ∧ d.hdr.pScr = pS := by
          injection harg_eq with h1 h2; injection h2 with h3
          exact ⟨h1, h3⟩
        rcases hps with ⟨rfl, rfl⟩
        have hfix_d : h'.FixedEq d.hdr := dynHdr_fixedEq_trans hfix' hfix
        have hz'_eq : dynScrZeroWords h' = dynScrZeroWords d.hdr := dynImproveScrZero_of_fixed hfix_d
        have hsh_pot := dynImprove_shrink_pot_and_cost
          (φ := d.φ) (K_sh := K_sh) (overhead := 200) (K := K)
          hM st.D.toRootedTD D'.toRootedTD hm_ge h2pot hK_sh200
        have hpot_lt' : tdPotential (leanDynWidth d.k) D'.toRootedTD <
            tdPotential (leanDynWidth d.k) st.D.toRootedTD := hsh_pot.1
        have hsh_cost := hsh_pot.2
        have hu_eq : d.unit = refRefineUnit d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates := by
          rw [DynImproveIn.unit]
        rw [← hu_eq] at hsh_cost
        wr_set st1 : DynImpState :=
          ⟨ms, h', a', D', Fin.val, 0, st.m, st.h.root, st.D.tree.height st.D.tree.root, 0⟩
        have hinv1 : DynImpMainInv d st1 := by
          unfold DynImpMainInv; dsimp only [st1]
          exact ⟨hfix_d, hv', by wr_linarith [hpot_lt', hpot_le], by wr_omega, fun h => by simp at h⟩
        have hmeas1 : 2 * tdPotential (leanDynWidth d.k) D'.toRootedTD + (1 - 0) <
            2 * tdPotential (leanDynWidth d.k) st.D.toRootedTD + (1 - st.done) := by
          rw [hdone0]; wr_linarith [hpot_lt']
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le st1 le_rfl) le_rfl)
        simp only [List.set_cons_succ, List.set_cons_zero]
        dsimp only [st1]
        rw [dynImprove_pure_mul_of_true hmeas1,
          dynImprove_pure_mul_of_true (⟨by rw [hdone0], hinv1⟩ : _ ∧ DynImpMainInv d st1)]
        rw [show shIn.s = d.s from rfl, show shIn.φ = d.φ from rfl,
          show shIn.M = d.M from rfl, show shIn.k = d.k from rfl, hz'_eq, hdone0]
        obtain ⟨-, -, -, -, -, -, -, -, hz_le_sh, hsh_le_scr⟩ := hBig ()
        have hrejoin :
            Assn.block (d.hdr.pScr + dynShrinkScrWords d.M d.k d.s.n)
              (d.hdr.scrSize - dynShrinkScrWords d.M d.k d.s.n) *
            (DynTDCoreHeap b h' a' d.s d.φ *
              Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
              Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr)
                (dynShrinkScrWords d.M d.k d.s.n - dynScrZeroWords d.hdr)) =
            DynTDCoreHeap b h' a' d.s d.φ *
              (Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
                Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)) := by
          rw [dynImproveScr_split_shrink hz_le_sh hsh_le_scr]
          generalize DynTDCoreHeap b h' a' d.s d.φ = Hcore
          ac_rfl
        rw [hrejoin]
        refine dynImprove_credits_gc ?_
        have hcast : ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) +
            (shCost : ℤ) + 200 ≤
            ((K * (d.unit * tdPotential (leanDynWidth d.k) st.D.toRootedTD) : ℕ) : ℤ) := by
          exact_mod_cast hsh_cost
        have hsz : argsSize [Expr.reg 0, Expr.reg 1] = 2 := rfl
        rw [hsz]; push_cast at hcast ⊢; wr_linarith [hcast]
  · -- Loop exit (`st.done ≠ 0`, hence `st.done = 1`): close `return 0`
    unfold DynImpMainInv at hinv
    rcases hinv with ⟨hfix, hv_st, hpot_le, hdone_le, hdone_post⟩
    have hdone1 : st.done = 1 := by wr_omega
    obtain ⟨hm_lt, hh_lt⟩ := hdone_post hdone1
    have hz_eq : dynScrZeroWords st.h = dynScrZeroWords d.hdr := dynImproveScrZero_of_fixed hfix
    obtain ⟨hpScr_eq, hscrSz_eq⟩ := dynImproveFixed_pScr_scrSize hfix
    refine SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le b (le_iSup_of_le st.h (le_iSup_of_le st.a (le_iSup_of_le st.m
        (le_iSup_of_le st.D (le_iSup_of_le st.nid le_rfl)))))) le_rfl)
    rw [hz_eq, hpScr_eq, hscrSz_eq]
    have hP : [b, d.hdr.pScr] = [b, d.hdr.pScr] ∧ (0 : ℕ) = 0 ∧
        st.h.FixedEq d.hdr ∧ DynTDCoreValid d.M d.k d.φ st.h st.a d.s st.D st.nid ∧
        st.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        st.D.tree.height st.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        tdPotential (leanDynWidth d.k) st.D.toRootedTD ≤
          tdPotential (leanDynWidth d.k) d.D.toRootedTD :=
      ⟨rfl, rfl, hfix, hv_st, hm_lt, hh_lt, hpot_le⟩
    dsimp only [Outcome.value]
    rw [dynImprove_pure_mul_of_true hP]
    refine dynImprove_ret_credits_gc ?_ ?_
    · simp only [List.prod_cons, List.prod_nil, mul_one]
      generalize DynTDCoreHeap b st.h st.a d.s d.φ = Hcore
      ac_rfl
    · rw [hdone1]; dsimp only [Expr.size]; push_cast; wr_omega
  · -- Loop entry credits
    rw [hcred_split, Nat.mul_add]
    dsimp only [initSt]
    push_cast
    wr_linarith [hK_unit]
  · -- Loop entry invariant
    unfold DynImpMainInv
    dsimp only [initSt]
    exact ⟨DynHdr.FixedEq.refl d.hdr, hv, le_rfl, by wr_omega, fun h => by simp at h⟩

end DynImproveMain

end MinorDecomp.Dyn
