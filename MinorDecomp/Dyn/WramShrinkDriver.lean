module

public import MinorDecomp.Dyn.WramShrinkDriverSpec

import MinorDecomp.Dyn.WramDynOpsUnifCl2
import MinorDecomp.Dyn.WramDynOpsUnifShrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Shrinking Driver Correctness and Module (`dynShrink_meets`, `shrinkDriverMod`, `[Dyn2023, Lemma 3.9]`)

Proves the separation-logic correctness and `O_{M, k, numColors, |φ|}(n + 1)` time bound of
`dynShrink` (`dynShrink_meets`) and packages the complete deterministic Word-RAM module
`shrinkDriverMod` with its end-to-end linking theorem `shrinkDriverMod_meetsO`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

private noncomputable def dynShrinkFlatSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec DynShrinkIn where
  pre := fun d args =>
    ⨆ (pActiveHdr : ℕ) (pScr : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      let A := witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ
      ⌜args = [pActiveHdr, pScr] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
        d.s.HasTreewidthAtMost d.k ∧
        C (d.k + 2) + C' * (d.k + 1) ≤ d.M ∧
        pActiveHdr + 36 < 2 ^ ws ∧
        pScr + dynShrinkScrWords d.M d.k d.s.n + 256 < 2 ^ ws ∧
        dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws⌝ *
      Assn.list pActiveHdr d.hdr.toList *
      Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pLeft a.left * Assn.list d.hdr.pRight a.right *
      Assn.list d.hdr.pBagLen a.bagLen * Assn.list d.hdr.pBag a.bag * Assn.list d.hdr.pEdges a.edges *
      Assn.list d.hdr.pDep a.dep * Assn.list d.hdr.pHeight a.height * Assn.list d.hdr.pSize a.size *
      Assn.list d.hdr.pCmp a.cmp * Assn.list d.hdr.pTop a.top *
      Assn.list d.hdr.pClState a.clState * Assn.list d.hdr.pWitState a.witState *
      Assn.list d.hdr.pClCtx [d.hdr.cCl, d.hdr.ell_aut] *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.hdr.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list d.hdr.pWitAcc (acceptTableList A) *
      Assn.list d.hdr.pFree a.freeStack *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (dynShrinkScrWords d.M d.k d.s.n - dynScrZeroWords d.hdr)
  post := fun d args r =>
    ⨆ (pActiveHdr : ℕ) (pScr : ℕ) (h' : DynHdr) (a' : DynTDArrays)
      (ms : ℕ) (D' : AnnotatedTD (Fin ms)),
      let A := witnessDTA (dynEllAut h'.k) d.numColors d.φ
      ⌜args = [pActiveHdr, pScr] ∧ r = 0 ∧
        h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' d.s D' Fin.val ∧
        ms < leanShrinkThreshLin d.M d.k d.s.n ∧
        D'.tree.height D'.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        2 * tdPotential (leanDynWidth d.k) D'.toRootedTD ≤ leanShrinkThreshLin d.M d.k d.s.n⌝ *
      Assn.list pActiveHdr h'.toList *
      Assn.list h'.pPar a'.par * Assn.list h'.pLeft a'.left * Assn.list h'.pRight a'.right *
      Assn.list h'.pBagLen a'.bagLen * Assn.list h'.pBag a'.bag * Assn.list h'.pEdges a'.edges *
      Assn.list h'.pDep a'.dep * Assn.list h'.pHeight a'.height * Assn.list h'.pSize a'.size *
      Assn.list h'.pCmp a'.cmp * Assn.list h'.pTop a'.top *
      Assn.list h'.pClState a'.clState * Assn.list h'.pWitState a'.witState *
      Assn.list h'.pClCtx [h'.cCl, h'.ell_aut] *
      Assn.list h'.pWitCtx (witCtxList (dynEllAut h'.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list h'.pWitAcc (acceptTableList A) *
      Assn.list h'.pFree a'.freeStack *
      Assn.list pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (pScr + dynScrZeroWords h') (dynShrinkScrWords d.M d.k d.s.n - dynScrZeroWords h')

set_option maxHeartbeats 800000 in
private lemma sd_se_hide_Q {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE ws p names l c Hs s Qpost) :
    SE ws p names l c Hs s Q :=
  h Q rfl

private lemma sd_se_hide_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, F = Hs.prod → SE ws p names l c [F] s Q) :
    SE ws p names l c Hs s Q :=
  (h Hs.prod rfl).tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl

private lemma sd_se_unhide_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {F : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = Hs.prod) (h : SE ws p names l c Hs s Q) :
    SE ws p names l c [F] s Q :=
  h.tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one, hF]; exact le_rfl

private lemma sd_se_focus1 {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A : Assn} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, F = rest.prod → SE ws p names l c [A, F] s Q) :
    SE ws p names l c (A :: rest) s Q :=
  (h rest.prod rfl).tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl

private lemma sd_se_unfocus1 {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A F : Assn} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = rest.prod) (h : SE ws p names l c (A :: rest) s Q) :
    SE ws p names l c [A, F] s Q :=
  h.tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one, hF]; exact le_rfl

private lemma sd_scr_split4 {pScr z0 scrTotW scr1 cap autScrW : ℕ}
    (hz : z0 ≤ scrTotW) (hsum : scrTotW = scr1 + cap + cap + autScrW) :
    Assn.list pScr (List.replicate z0 0) * Assn.block (pScr + z0) (scrTotW - z0) ≤
      Assn.block pScr scr1 * Assn.block (pScr + scr1) cap *
      Assn.block (pScr + scr1 + cap) cap * Assn.block (pScr + scr1 + cap + cap) autScrW := by
  have h0 : Assn.list pScr (List.replicate z0 0) * Assn.block (pScr + z0) (scrTotW - z0) ≤
      Assn.block pScr scrTotW := by
    refine le_trans (mul_le_mul' (list_le_block_lb pScr _) le_rfl) ?_
    rw [List.length_replicate, ← Assn.block_add]
    exact le_of_eq (congrArg (Assn.block pScr) (by omega))
  refine le_trans h0 (le_of_eq ?_)
  rw [hsum, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc]

private lemma sd_scr_rejoin4 {pScr scr1 cap autScrW ms scrTotW z0 : ℕ} {botOrd : List ℕ}
    (hbot : botOrd.length = ms) (hms : ms ≤ cap)
    (hsum : scrTotW = scr1 + cap + cap + autScrW) (hz : z0 ≤ scrTotW) :
    Assn.block pScr scr1 * Assn.block (pScr + scr1) cap *
      Assn.list (pScr + scr1 + cap) botOrd *
      Assn.block (pScr + scr1 + cap + ms) (cap - ms) *
      Assn.block (pScr + scr1 + cap + cap) autScrW ≤
    Assn.block pScr z0 * Assn.block (pScr + z0) (scrTotW - z0) := by
  have hb : Assn.list (pScr + scr1 + cap) botOrd *
      Assn.block (pScr + scr1 + cap + ms) (cap - ms) ≤
      Assn.block (pScr + scr1 + cap) cap := by
    refine le_trans (mul_le_mul' (list_le_block_lb _ botOrd) le_rfl) ?_
    rw [hbot, ← Assn.block_add]; exact le_of_eq (congrArg (Assn.block _) (by omega))
  have hle : Assn.block pScr scr1 * Assn.block (pScr + scr1) cap *
      Assn.list (pScr + scr1 + cap) botOrd *
      Assn.block (pScr + scr1 + cap + ms) (cap - ms) *
      Assn.block (pScr + scr1 + cap + cap) autScrW ≤
      Assn.block pScr scr1 * Assn.block (pScr + scr1) cap *
      Assn.block (pScr + scr1 + cap) cap * Assn.block (pScr + scr1 + cap + cap) autScrW := by
    have hre : ∀ (a b c d e : Assn), a * b * c * d * e = (a * b) * (c * d) * e := fun _ _ _ _ _ => by ac_rfl
    rw [hre]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hb) le_rfl
  refine le_trans hle (le_of_eq ?_)
  have h1 : Assn.block pScr scr1 * Assn.block (pScr + scr1) cap = Assn.block pScr (scr1 + cap) :=
    (Assn.block_add pScr scr1 cap).symm
  have h2 : Assn.block pScr (scr1 + cap) * Assn.block (pScr + scr1 + cap) cap =
      Assn.block pScr (scr1 + cap + cap) := by
    rw [Nat.add_assoc pScr scr1 cap, ← Assn.block_add]
  have h3 : Assn.block pScr (scr1 + cap + cap) * Assn.block (pScr + scr1 + cap + cap) autScrW =
      Assn.block pScr scrTotW := by
    rw [show pScr + scr1 + cap + cap = pScr + (scr1 + cap + cap) by omega, ← Assn.block_add, ← hsum]
  rw [h1, h2, h3, ← Assn.block_add]
  exact congrArg (Assn.block pScr) (by omega)

set_option maxHeartbeats 800000 in
private theorem dynShrink_meets_flat {ws : ℕ} {prog : Program} {f phase1P phase2aP phase2bP fillP : ℕ}
    {C : ℕ → ℕ} {C' K1 K2a K2b Kfill : ℕ}
    (hf : prog.procs[f]? = some (dynShrink phase1P phase2aP phase2bP fillP))
    (hp1 : Meets ws prog phase1P ((dynShrinkPhase1Spec ws C C').withCost fun d _ =>
      K1 * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (hp2a : Meets ws prog phase2aP ((dynShrinkPhase2aSpec ws).withCost fun d _ =>
      K2a * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (hp2b : Meets ws prog phase2bP ((dynShrinkPhase2bSpec ws).withCost fun d _ =>
      K2b * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1))) :
    Meets ws prog f ((dynShrinkFlatSpec ws C C').withCost fun d _ =>
      (K1 + K2a + K2b + 4 * Kfill + 300) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) := by
  sep_enter d with hv htw hCM hpHdr_ws hpScr_ws hws
  have hM1 : 1 ≤ d.M := hv.one_le_M
  have hp := hv.params
  have hn_eq : d.hdr.n = d.s.n := hp.1
  have hk_eq : d.hdr.k = d.k := hp.2.1
  have hell_eq : d.hdr.ell_aut = dynEllAut d.k := hp.2.2.2.1
  have hB_eq : d.hdr.B = dynBagCap d.k := hp.2.2.2.2.1
  have hcCl_eq : d.hdr.cCl = leanSmallClosureC d.k := hp.2.2.2.2.2.1
  have hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n := hp.2.2.2.2.2.2.1
  have hM_eq : d.hdr.M = d.M := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen36 : d.hdr.toList.length = 36 := d.hdr.toList_length
  have hdep0_len : a.dep.length = d.hdr.cap := hv.dep_len
  have htop0_len : a.top.length = d.s.n := hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have hh0_len : a.height.length = d.hdr.cap := hv.clRep.wellSized.2.2.2.2.2.2.2.1
  have hs0_len : a.size.length = d.hdr.cap := hv.clRep.wellSized.2.2.2.2.2.2.2.2.1
  have hc0_len : a.cmp.length = d.hdr.cap := hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.1
  have hcl0_len : a.clState.length = d.hdr.cap * dynScl d.k := hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
  have hwit0_len : a.witState.length = d.hdr.cap * dynSwit d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates :=
    hv.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
  have hdw := dynShrink_word_bounds hM1 hcap_eq hpScr_ws hws
  obtain ⟨⟨h2cp_ws, h3b_ws, h14b0_ws, hln_unfold, hpScr_end_ws, h2ncap_ws⟩, hz_le_raw⟩ := hdw
  have hz_eq : dynScrZeroWords d.hdr = 2 * (d.s.n + d.hdr.cap) := by unfold dynScrZeroWords; rw [hn_eq]
  have hz_le : dynScrZeroWords d.hdr ≤ dynShrinkScrWords d.M d.k d.s.n := hz_eq.symm ▸ hz_le_raw
  have hkeep : Unit → _ := fun () => And.intro hv (And.intro hp (And.intro htw (And.intro hCM
    (And.intro hpScr_ws (And.intro hws (And.intro hcl0_len hwit0_len))))))
  clear hv hp htw hCM hpScr_ws hws hcl0_len hwit0_len
  -- Generalize large/exponential terms before `sep_step`:
  generalize hwc : witCtxList (dynEllAut d.hdr.k) d.s.n d.numColors d.s.colorMask
    (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ) = witCtxL
  generalize hwa : acceptTableList (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ) = witAccL
  generalize hCCW : dynShrinkCostConst d.M d.k d.numColors d.φ = ccW
  generalize hScrTot : dynShrinkScrWords d.M d.k d.s.n = scrTotW
  generalize hlnW : dynShrinkLeanNeed d.M d.k d.s.n = lnW
  have hscr_sum : scrTotW =
      ((2 + 2 * (d.k * d.s.n + 1)) + 9 + lnW) +
      d.hdr.cap + d.hdr.cap +
      (3 * dynBagCap d.k + max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
        (witEvalScrWords (dynEllAut d.k))) := by
    rw [← hScrTot, ← hlnW]; unfold dynShrinkScrWords; rw [hcap_eq]; dsimp only; wr_omega
  generalize hAutScrW : 3 * dynBagCap d.k +
    max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k)) (witEvalScrWords (dynEllAut d.k)) = autScrW
  rw [hAutScrW] at hscr_sum
  rw [hlnW] at hpScr_end_ws
  have hz_le' : dynScrZeroWords d.hdr ≤ scrTotW := hScrTot ▸ hz_le
  -- Hide `Nat` equalities mentioning large/exponential defs behind `Unit → _`:
  have hkeepEq : Unit → _ := fun () => And.intro hScrTot (And.intro hAutScrW (And.intro hCCW
    (And.intro hwc (And.intro hwa (And.intro hcap_eq (And.intro hcCl_eq hlnW))))))
  clear hScrTot hAutScrW hCCW hwc hwa hcap_eq hcCl_eq hlnW hz_le hz_le_raw
  refine sd_se_hide_Q fun Qpost hQpost => ?_
  -- Merge zero prefix + tail into `Assn.block pScr scrTotW` and split into 4 regions in ONE step:
  wr_set scr1 := (2 + 2 * (d.k * d.s.n + 1)) + 9 + lnW
  sep_apply (sd_scr_split4 (pScr := pScr) (scr1 := scr1) (cap := d.hdr.cap) (autScrW := autScrW)
    hz_le' hscr_sum)
  -- Read 4 header fields (focusing `d.hdr.toList`, only 2 live atoms and hidden Q):
  refine sd_se_focus1 fun Fhdr hFhdr => ?_
  sep_step -- n := mem[pActiveHdr]
  sep_step -- k := mem[pActiveHdr + 1]
  sep_step -- cap := mem[pActiveHdr + 6]
  sep_step -- M := mem[pActiveHdr + 35]
  subst n k cap M
  simp only [dynHdr_get_0, dynHdr_get_1, dynHdr_get_6, dynHdr_get_35]
  rw [hn_eq, hk_eq, hM_eq]
  refine sd_se_unfocus1 hFhdr ?_
  sep_words
  refine sd_se_hide_Hs fun Farith hFarith => ?_
  sep_step -- capPairs := k * n + 1
  sep_step -- bBud := M * (n + 1)
  sep_step -- b0 := 3 * k + 3
  have hln1_ws : 8 + (bBud + (3 * bBud) * (b0 + 4) + 8) + (12 * bBud + 16) < 2 ^ ws := by
    rw [hbBud, hb0]; wr_omega
  have hln2_ws : (2 * bBud) * (14 + 7 * b0) + 6 * b0 + 32 < 2 ^ ws := by
    rw [hbBud, hb0]; wr_omega
  have hln_tot_ws : 8 + (8 + (bBud + (3 * bBud) * (b0 + 4) + 8) + (12 * bBud + 16)) +
      ((2 * bBud) * (14 + 7 * b0) + 6 * b0 + 32) < 2 ^ ws := by
    rw [hbBud, hb0]; exact hln_unfold
  clear hln_unfold
  sep_step -- ln1 := ...
  sep_step -- ln2 := ...
  have hln_eq_w : 8 + ln1 + ln2 = lnW := by
    rw [← (hkeepEq ()).2.2.2.2.2.2.2]; unfold dynShrinkLeanNeed; dsimp only
    rw [hln1, hln2, hbBud, hb0]
  have hln_s_ws : 8 + ln1 + ln2 < 2 ^ ws := by
    rw [hln1, hln2]; exact hln_tot_ws
  clear hln1_ws hln2_ws hln_tot_ws h3b_ws h14b0_ws
  sep_step -- leanNeed := 8 + ln1 + ln2
  have hln_eq : leanNeed = lnW := by wr_omega
  rw [hln_eq]
  clear hln_eq hln_s_ws hln_eq_w hleanNeed hln1 hln2 hbBud hb0
  sep_step -- pTopOrd := pScr + 2 + 2 * capPairs + 9 + lnW
  have hpTop_eq : pTopOrd = pScr + scr1 := by dsimp only [scr1]; wr_omega
  rw [hpTop_eq]
  clear hpTop_eq hpTopOrd hcapPairs h2cp_ws
  sep_step -- pBotOrd := pTopOrd + cap
  subst pBotOrd
  sep_step -- pAutScr := pBotOrd + cap
  subst pAutScr
  refine sd_se_unhide_Hs hFarith ?_
  -- Call Phase 1:
  sep_apply (show Assn.block pScr scr1 =
      Assn.block pScr ((2 + 2 * (d.k * d.s.n + 1)) + 9 + dynShrinkLeanNeed d.M d.k d.s.n) by
    dsimp only [scr1]; rw [(hkeepEq ()).2.2.2.2.2.2.2])
  have hws := (hkeep ()).2.2.2.2.2.1
  have hpScr_ws1 : pScr + dynShrinkScrWords d.M d.k d.s.n + 256 < 2 ^ ws := (hkeep ()).2.2.2.2.1
  have hv := (hkeep ()).1
  have htw := (hkeep ()).2.2.1
  have hCM := (hkeep ()).2.2.2.1
  have hpHdr_ws1 : pActiveHdr + 36 < 2 ^ ws := hpHdr_ws
  sep_step from (ShrinkPhase1In.mk d.numColors d.m d.M d.k d.φ d.hdr a d.s d.D nid)
  rw [(hkeepEq ()).2.2.1]
  clear hv htw hCM hws hpHdr_ws1 hpScr_ws1
  wr_set h' : DynHdr := { d.hdr with mLive := ms, root := rootOut, nFree := d.hdr.cap - ms }
  obtain ⟨D_out, hD_td, hD_bin, hD_w, hD_root, hD_ht, hD_pot, htree, hlive_bags⟩ :=
    (by assumption : ∃ D_out : RootedTD (Fin ms), _)
  have hthresh : Unit → ms < leanShrinkThreshLin d.M d.k d.s.n ∧
      D_out.tree.height D_out.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
      2 * tdPotential (leanDynWidth d.k) D_out ≤ leanShrinkThreshLin d.M d.k d.s.n :=
    fun () => ⟨h_7, hD_ht, hD_pot⟩
  clear h_7 h_14 hD_ht hD_pot
  -- Split `Assn.list pScr G0.encode` into `[G0.n, G0.m]` and `flatPairs G0.edges` at `pScr + 2`:
  sep_apply (show Assn.list pScr G0.encode =
      Assn.list pScr [G0.n, G0.m] * Assn.list (pScr + 2) (flatPairs G0.edges) by
    rw [graph_encode_eq_cons_flatPairs,
      show G0.n :: G0.m :: flatPairs G0.edges = [G0.n, G0.m] ++ flatPairs G0.edges from rfl,
      Assn.list_append]; rfl)
  -- Call Phase 2a:
  have hws := (hkeep ()).2.2.2.2.2.1
  have hp2a_params := dynHdr_paramsMatch_update (ms := ms) (rootOut := rootOut) (nFree := d.hdr.cap - ms) (hkeep ()).2.1
  have hmLive_2a : h'.mLive = ms := rfl
  have hroot_2a : h'.root = D_out.tree.root.1 := hD_root.symm
  have hdep0_len' : a.dep.length = h'.cap := hdep0_len
  have hpHdr_ws2a : pActiveHdr + 36 < 2 ^ ws := hpHdr_ws
  have hpG2_ws : pScr + 2 < 2 ^ ws := by wr_omega
  have hpTop_2cap_ws : pScr + scr1 + 2 * h'.cap < 2 ^ ws := by dsimp only [h']; wr_omega
  sep_step from (ShrinkPhase2aIn.mk d.numColors ms d.M d.k d.φ h' d.s G0 D_out hD_td
    par' left' right' bl' bag' a.dep a.top)
  rw [(hkeepEq ()).2.2.1]
  clear hws hpHdr_ws2a hpG2_ws hpTop_2cap_ws hmLive_2a hroot_2a
  -- Reclaim `pScr` (`[G0.n, G0.m]`, `flatPairs G0.edges`, tail, `9 + leanNeed`) in 2-atom steps:
  have hG0_len : G0.encode.length = 2 + 2 * G0.m := by
    rw [graph_encode_eq_cons_flatPairs]; simp [flatPairs_length, Graph.m]; wr_omega
  sep_apply (show Assn.list pScr [G0.n, G0.m] * Assn.list (pScr + 2) (flatPairs G0.edges) ≤
      Assn.block pScr G0.encode.length by
    have h1 : Assn.list pScr [G0.n, G0.m] * Assn.list (pScr + 2) (flatPairs G0.edges) =
        Assn.list pScr G0.encode := by
      rw [graph_encode_eq_cons_flatPairs,
        show G0.n :: G0.m :: flatPairs G0.edges = [G0.n, G0.m] ++ flatPairs G0.edges from rfl,
        Assn.list_append]; rfl
    rw [h1]; exact list_le_block_lb pScr G0.encode)
  sep_apply (show Assn.block pScr G0.encode.length *
      Assn.block (pScr + G0.encode.length) (2 * (d.k * d.s.n + 1 - G0.m)) =
      Assn.block pScr (2 + 2 * (d.k * d.s.n + 1)) by
    rw [← Assn.block_add]; exact congrArg (Assn.block pScr) (by wr_omega))
  sep_apply (show Assn.block pScr (2 + 2 * (d.k * d.s.n + 1)) *
      Assn.block (pScr + 2 + 2 * (d.k * d.s.n + 1)) (9 + dynShrinkLeanNeed d.M d.k d.s.n) =
      Assn.block pScr scr1 by
    have heq : pScr + 2 + 2 * (d.k * d.s.n + 1) = pScr + (2 + 2 * (d.k * d.s.n + 1)) := by wr_omega
    rw [heq, (hkeepEq ()).2.2.2.2.2.2.2, ← Assn.block_add]; exact congrArg (Assn.block pScr) (by dsimp only [scr1]; wr_omega))
  -- Call Phase 2b:
  wr_set AT := annotatedOfRootedTD D_out hD_td
  have hAT : AT.IsAnnotatedTD d.s.adj (Finset.range d.s.n) := annotatedOfRootedTD_isAnnotatedTD D_out hD_td
  have hmLive' : h'.mLive = ms := rfl
  have hAT_bin : AT.tree.IsBinary := hD_bin
  have hAT_w : AT.toRootedTD.WidthAtMost (leanDynWidth d.k) := hD_w
  have hAT_tree : FlatBinTree ms h'.cap AT.toRootedTD par' left' right' := htree
  have hbl_len_2b : bl'.length = h'.cap := by assumption
  have hbag_len_2b : bag'.length = h'.cap * dynBagCap d.k := by rw [← hB_eq]; assumption
  have hedg_len_2b : edges'.length = h'.cap * (dynBagCap d.k * dynBagCap d.k) := by rw [← hB_eq]; assumption
  have hh0_len' : a.height.length = h'.cap := hh0_len
  have hs0_len' : a.size.length = h'.cap := hs0_len
  have hc0_len' : a.cmp.length = h'.cap := hc0_len
  sep_apply (show Assn.list d.hdr.pClCtx [d.hdr.cCl, d.hdr.ell_aut] =
      Assn.list h'.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] by rw [(hkeepEq ()).2.2.2.2.2.2.1, hell_eq])
  sep_apply (show Assn.list d.hdr.pWitCtx witCtxL =
      Assn.list h'.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.k) d.numColors d.φ)) by rw [← (hkeepEq ()).2.2.2.1, hk_eq])
  sep_apply (show Assn.block (pScr + scr1 + d.hdr.cap + d.hdr.cap) autScrW =
      Assn.block (pScr + scr1 + d.hdr.cap + d.hdr.cap)
        (3 * dynBagCap d.k + max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
          (witEvalScrWords (dynEllAut d.k))) by rw [← (hkeepEq ()).2.1])
  have hnodes_2b : ∀ v : Fin ms, bl'.getD v.1 0 = (AT.bag v).card ∧
      flatRow bag' (dynBagCap d.k) v.1 = encodeBagRow (dynBagCap d.k) (AT.bag v) ∧
      flatRow edges' (dynBagCap d.k * dynBagCap d.k) v.1 =
        encodeClAdj (dynBagCap d.k) (bagFinGraph (AT.bag v) (AT.edges v)) :=
    fun v => ⟨(hlive_bags v).1, hB_eq ▸ (hlive_bags v).2,
      hB_eq ▸ (by assumption : ∀ v : Fin ms, flatRow edges' (h'.B * h'.B) v.1 =
        encodeClAdj h'.B (bagFinGraph (AT.bag v) (AT.edges v))) v⟩
  have hws := (hkeep ()).2.2.2.2.2.1
  have hcl0_len' : a.clState.length = h'.cap * dynScl d.k := (hkeep ()).2.2.2.2.2.2.1
  have hwit0_len' : a.witState.length = h'.cap * dynSwit d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates :=
    (hkeep ()).2.2.2.2.2.2.2
  have hpHdr_ws2b : pActiveHdr + 36 < 2 ^ ws := hpHdr_ws
  sep_step from (ShrinkPhase2bIn.mk d.numColors ms d.M d.k d.φ h' d.s AT hAT
    par' left' right' bl' bag' edges' a.height a.size a.cmp a.clState a.witState)
  rw [(hkeepEq ()).2.2.1]
  clear hws hcl0_len' hwit0_len' hpHdr_ws2b
  -- Assemble `a' : DynTDArrays` and `DynTDCoreValid`:
  wr_set a' : DynTDArrays :=
    ⟨par', left', right', bl', bag', edges', dep', h'_1, s', c', top', cl', wit', free'⟩
  obtain ⟨_, hcl_eq, hwit_eq⟩ := (by assumption : ∃ _ : AT.tree.IsBinary, _)
  have hv' : DynTDCoreValid d.M d.k d.φ h' a' d.s AT Fin.val :=
    shrink_dynTDCoreValid hM1 hp2a_params rfl hD_root.symm rfl hAT hD_bin hD_w htree
      hbl_len_2b hbag_len_2b hedg_len_2b
      h_7 h_14 h_19 h_20 h_21 h_22 h_23 h_11
      (fun v => (hnodes_2b v).1) (fun v => (hnodes_2b v).2.1) (fun v => (hnodes_2b v).2.2)
      h_17 h_24 hcl_eq hwit_eq h_12 h_13
  have hfixed : h'.FixedEq d.hdr := dynHdr_fixedEq_update d.hdr ms rootOut (d.hdr.cap - ms)
  wr_set botOrd := (bfsQueueRun h'.cap left' right' AT.tree.root.1 ms).reverse
  have hbot_len : botOrd.length = ms := (bfsReverse_bottomUp htree).1
  have hms_le : ms ≤ d.hdr.cap := htree.ms_le
  have hcr_tot : K1 * ((d.s.n + 1) * ccW) + K2a * ((d.s.n + 1) * ccW) + K2b * ((d.s.n + 1) * ccW) +
      Kfill * (2 * (d.s.n + d.hdr.cap) + 1) + 250 ≤
      (K1 + K2a + K2b + 4 * Kfill + 300) * ((d.s.n + 1) * ccW) := by
    rw [← (hkeepEq ()).2.2.1]; exact dynShrink_credit_bound (numColors := d.numColors) (φ := d.φ) (hkeepEq ()).2.2.2.2.2.1
  clear hkeep hp1 hp2a hp2b hcl_eq hwit_eq hnodes_2b hp2a_params htree hlive_bags
    h_7 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20 h_21 h_22 h_23 h_24 h_25
  -- Restore opaque `autScrW`, `witCtxL`, and `[h'.cCl, h'.ell_aut]`, then rejoin scratch and split at `2 * (n + cap)`:
  sep_apply (show Assn.block (pScr + scr1 + d.hdr.cap + d.hdr.cap)
      (3 * dynBagCap d.k + max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
        (witEvalScrWords (dynEllAut d.k))) =
      Assn.block (pScr + scr1 + d.hdr.cap + d.hdr.cap) autScrW by rw [(hkeepEq ()).2.1])
  sep_apply (show Assn.list h'.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] =
      Assn.list h'.pClCtx [h'.cCl, h'.ell_aut] by dsimp only [h']; rw [(hkeepEq ()).2.2.2.2.2.2.1, hell_eq])
  sep_apply (show Assn.list h'.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
      (witnessDTA (dynEllAut d.k) d.numColors d.φ)) =
      Assn.list h'.pWitCtx witCtxL by rw [← (hkeepEq ()).2.2.2.1, hk_eq])
  sep_apply (sd_scr_rejoin4 (pScr := pScr) (scr1 := scr1) (cap := d.hdr.cap) (autScrW := autScrW)
    (scrTotW := scrTotW) (z0 := 2 * (d.s.n + d.hdr.cap)) hbot_len hms_le hscr_sum (by wr_omega))
  sep_apply (show Assn.block pScr (2 * (d.s.n + d.hdr.cap)) =
      ⨆ lZ : List ℕ, ⌜lZ.length = 2 * (d.s.n + d.hdr.cap)⌝ * Assn.list pScr lZ from rfl)
  -- Zero the first `2 * (n + cap) = dynScrZeroWords h'` words of `pScr`:
  sep_step from (lZ, 0)
  rw [show lZ.length = 2 * (d.s.n + d.hdr.cap) by assumption]
  have hzero_eq : dynScrZeroWords h' = 2 * (d.s.n + d.hdr.cap) := by
    unfold dynScrZeroWords; dsimp only [h']; rw [hn_eq]
  sep_apply (show Assn.list pScr (List.replicate (2 * (d.s.n + d.hdr.cap)) 0) *
      Assn.block (pScr + 2 * (d.s.n + d.hdr.cap)) (scrTotW - 2 * (d.s.n + d.hdr.cap)) =
      Assn.list pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (pScr + dynScrZeroWords h') (dynShrinkScrWords d.M d.k d.s.n - dynScrZeroWords h') by
    rw [hzero_eq, ← (hkeepEq ()).1])
  sep_apply (show Assn.list h'.pWitCtx witCtxL =
      Assn.list h'.pWitCtx (witCtxList (dynEllAut h'.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut h'.k) d.numColors d.φ)) by rw [← (hkeepEq ()).2.2.2.1])
  sep_apply (show Assn.list h'.pWitAcc witAccL =
      Assn.list h'.pWitAcc (acceptTableList (witnessDTA (dynEllAut h'.k) d.numColors d.φ)) by rw [← (hkeepEq ()).2.2.2.2.1])
  have hms_th : ms < leanShrinkThreshLin d.M d.k d.s.n := (hthresh ()).1
  have hAT_ht : AT.tree.height AT.tree.root < leanHeightLimitLin d.M d.k d.s.n := (hthresh ()).2.1
  have hAT_pot : 2 * tdPotential (leanDynWidth d.k) AT.toRootedTD ≤ leanShrinkThreshLin d.M d.k d.s.n := (hthresh ()).2.2
  clear hthresh hkeepEq hfill
  subst hQpost
  -- Close `return 0` directly via `SE.ret` with explicit existential witnesses:
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl ?_
  rw [mul_comm]
  refine Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc (by dsimp only [Expr.size]; wr_omega))
  refine le_trans ?_ (le_iSup _ pActiveHdr)
  refine le_trans ?_ (le_iSup _ pScr)
  refine le_trans ?_ (le_iSup _ h')
  refine le_trans ?_ (le_iSup _ a')
  refine le_trans ?_ (le_iSup _ ms)
  refine le_trans ?_ (le_iSup _ AT)
  dsimp only [Outcome.value]
  simp only [mul_assoc, true_and]
  revert hms_th hAT_ht hAT_pot
  generalize leanShrinkThreshLin d.M d.k d.s.n = thW
  generalize leanHeightLimitLin d.M d.k d.s.n = htW
  generalize dynShrinkScrWords d.M d.k d.s.n = scrG
  intro hms_th hAT_ht hAT_pot
  refine Assn.le_pure_mul ⟨hfixed, hv', hms_th, hAT_ht, hAT_pot⟩ ?_
  simp only [List.prod_cons, List.prod_nil, mul_one]
  dsimp only [a']
  have hptrs : h'.pPar = d.hdr.pPar ∧ h'.pLeft = d.hdr.pLeft ∧ h'.pRight = d.hdr.pRight ∧
      h'.pBagLen = d.hdr.pBagLen ∧ h'.pBag = d.hdr.pBag ∧ h'.pEdges = d.hdr.pEdges ∧
      h'.pDep = d.hdr.pDep ∧ h'.pHeight = d.hdr.pHeight ∧ h'.pSize = d.hdr.pSize ∧
      h'.pCmp = d.hdr.pCmp ∧ h'.pTop = d.hdr.pTop ∧ h'.pClState = d.hdr.pClState ∧
      h'.pWitState = d.hdr.pWitState ∧ h'.pFree = d.hdr.pFree :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2.1, hptrs.2.2.2.2.2.1,
    hptrs.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.1,
    hptrs.2.2.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.2.2.2.1,
    hptrs.2.2.2.2.2.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.2.2.2.2.2]
  generalize h'.toList = hlG
  generalize witCtxList (dynEllAut h'.k) d.s.n d.numColors d.s.colorMask
    (witnessDTA (dynEllAut h'.k) d.numColors d.φ) = wcG
  generalize acceptTableList (witnessDTA (dynEllAut h'.k) d.numColors d.φ) = waG
  generalize List.replicate (dynScrZeroWords h') 0 = zG
  generalize dynScrZeroWords h' = zsG
  exact le_of_eq (by ac_rfl)

/-- Separation-logic correctness and `O_{M, k, numColors, |φ|}(n + 1)` cost theorem for `dynShrink`
(`[Dyn2023, Lemma 3.9]`). -/
theorem dynShrink_meets {ws : ℕ} {prog : Program} {f phase1P phase2aP phase2bP fillP : ℕ}
    {C : ℕ → ℕ} {C' K1 K2a K2b Kfill : ℕ}
    (hf : prog.procs[f]? = some (dynShrink phase1P phase2aP phase2bP fillP))
    (hp1 : Meets ws prog phase1P ((dynShrinkPhase1Spec ws C C').withCost fun d _ =>
      K1 * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (hp2a : Meets ws prog phase2aP ((dynShrinkPhase2aSpec ws).withCost fun d _ =>
      K2a * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (hp2b : Meets ws prog phase2bP ((dynShrinkPhase2bSpec ws).withCost fun d _ =>
      K2b * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1))) :
    Meets ws prog f ((dynShrinkSpec ws C C').withCost fun d _ =>
      (K1 + K2a + K2b + 4 * Kfill + 300) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) :=
  (dynShrink_meets_flat hf hp1 hp2a hp2b hfill).conseq
    (fun d args => by
      have heq : ((dynShrinkSpec ws C C').withCost fun d _ =>
          (K1 + K2a + K2b + 4 * Kfill + 300) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)).pre d args =
        ((dynShrinkFlatSpec ws C C').withCost fun d _ =>
          (K1 + K2a + K2b + 4 * Kfill + 300) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)).pre d args := by
        simp only [Spec.withCost, dynShrinkSpec, dynShrinkFlatSpec, DynTDCoreHeap, mul_assoc]
      rw [heq]; exact Assn.le_mul_gc _)
    (fun d args r => by
      simp only [Spec.withCost]
      have heq : (dynShrinkFlatSpec ws C C').post d args r = (dynShrinkSpec ws C C').post d args r := by
        simp only [dynShrinkSpec, dynShrinkFlatSpec, DynTDCoreHeap, mul_assoc]
      rw [heq]; exact Assn.le_mul_gc _)

/-- Deterministic Word-RAM module exporting `dynShrink` and all shrink-driver helpers. -/
def shrinkDriverMod : Module String :=
  ⟨[
    ("tdCopyRemapCap", fun _ => tdCopyRemapCap),
    ("tdWidenBags", fun i => tdWidenBags (i "copy") (i "fill")),
    ("tdInitFreeSuffix", fun _ => tdInitFreeSuffix),
    ("tdShrinkInstall", fun i => tdShrinkInstall (i "fill") (i "copy")
      (i "tdCopyRemapCap") (i "tdWidenBags") (i "tdInitFreeSuffix")),
    ("tdBfsOrders", fun _ => tdBfsOrders),
    ("tdPlaceAllEdges", fun i => tdPlaceAllEdges (i "tdPlaceEdge")),
    ("dynShrinkPhase1", fun i => dynShrinkPhase1 (i "tdExtractGraph") (i "fill")
      (i "tdLeanToShallow") (i "tdShrinkInstall")),
    ("dynShrinkPhase2a", fun i => dynShrinkPhase2a (i "tdBfsOrders") (i "tdComputeDepths")
      (i "tdUpdateTopList") (i "tdPlaceAllEdges")),
    ("dynShrinkPhase2b", fun i => dynShrinkPhase2b (i "tdRebuildBottomUp")
      (i "witTdRebuildBottomUp")),
    ("dynShrink", fun i => dynShrink (i "dynShrinkPhase1") (i "dynShrinkPhase2a")
      (i "dynShrinkPhase2b") (i "fill"))
  ]⟩

theorem shrinkDriverMod_noRand : shrinkDriverMod.NoRand := by
  unfold shrinkDriverMod; wram_no_rand

/-- End-to-end linking theorem for `shrinkDriverMod` with a single program-independent constant
`Ksh`: in every program placing all dependency modules and a `LeanContract` implementation
`leanName`, `"dynShrink"` meets `dynShrinkSpec ws C C'` in time
`Ksh * ((n + 1) * dynShrinkCostConst M k numColors φ)` (`[Dyn2023, Lemma 3.9]`). -/
theorem shrinkDriverMod_meetsO :
    ∃ Ksh : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ}
      {leanName : String} {C : ℕ → ℕ} {C' : ℕ},
      arrayMod.Placed prog idx →
      typSeqMod.Placed prog idx →
      adjMod.Placed prog idx →
      bfsMod.Placed prog idx →
      tdDecodeBagsMod.Placed prog idx →
      tdDecodeTreeMod.Placed prog idx →
      tdBinarizeMod.Placed prog idx →
      leanInitMod.Placed prog idx →
      shallowTDMod.Placed prog idx →
      shallowDriverMod.Placed prog idx →
      (leanShallowMod leanName).Placed prog idx →
      graphExtractMod.Placed prog idx →
      clCoreMod.Placed prog idx →
      clTorsoMod.Placed prog idx →
      clAutMod.Placed prog idx →
      clAutWrapMod.Placed prog idx →
      prefixEngineMod.Placed prog idx →
      (prefixDataMod "clAutEvalWrap").Placed prog idx →
      (prefixDriverMod "tdRecomputeNode").Placed prog idx →
      witnessAutMod.Placed prog idx →
      witnessEvalMod.Placed prog idx →
      witPrefixMod.Placed prog idx →
      shrinkDriverMod.Placed prog idx →
      Meets ws prog (idx leanName) (leanSpec ws C C') →
      Meets ws prog (idx "dynShrink")
        ((dynShrinkSpec ws C C').withCost fun d _ =>
          Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) := by
  obtain ⟨Klean, hleanUnif⟩ := tdLeanToShallow_meets_unif
  let Kinst := 5 * kUnifFill + kUnifCopy + 3 * 60 + 2 * (kUnifCopy + kUnifFill + 70) + 40 + 200
  let K1 := kExtractGraph + kUnifFill + Klean + Kinst + 400
  let K2a := 140 + 70 + kTdUpdateTopList + (kTdPlaceEdge + 60) + 250
  let K2b := kClRebuild + kWitRebuild + 250
  refine ⟨K1 + K2a + K2b + 4 * kUnifFill + 300, ?_⟩
  intro ws prog idx leanName C C' ha ht hadj hbfs hdb hdt hbin hli hs hsd hls hge
    hclC hclT hclA hclW hpe hpd hpr hwa hwe hwp hsdr hlean
  have hp_sh := hsdr "dynShrink" (fun i => dynShrink (i "dynShrinkPhase1") (i "dynShrinkPhase2a")
    (i "dynShrinkPhase2b") (i "fill")) (by first | mem_step | simp [shrinkDriverMod])
  by_cases hw : 1 < 2 ^ ws
  · have hcopy := copy_meets_unif (ws := ws) ha
    have hfillM := fill_meets_unif (ws := ws) ha
    have hrem : Meets ws prog (idx "tdCopyRemapCap")
        ((tdCopyRemapCapSpec ws).withCost fun (_, _, ms, _, _) _ => 60 * (ms + 1)) :=
      (tdCopyRemapCap_meets (hsdr "tdCopyRemapCap" (fun _ => tdCopyRemapCap)
        (by first | mem_step | simp [shrinkDriverMod]))).withCost_mono fun (_, _, ms, _, _) _ => by dsimp only; wr_omega
    have hwid : Meets ws prog (idx "tdWidenBags")
        ((tdWidenBagsSpec ws).withCost fun d _ =>
          (kUnifCopy + kUnifFill + 70) * (d.ms * (d.B + 1) + 1)) :=
      (tdWidenBags_meets
        (hsdr "tdWidenBags" (fun i => tdWidenBags (i "copy") (i "fill")) (by first | mem_step | simp [shrinkDriverMod]))
        hcopy hfillM).withCost_mono fun d _ => by
          have h1 : (kUnifCopy + kUnifFill) * (d.B + 1) + 70 ≤
              (kUnifCopy + kUnifFill + 70) * (d.B + 1) := by wr_nlinarith
          have h2 := Nat.mul_le_mul_left d.ms h1
          wr_nlinarith
    have hfree : Meets ws prog (idx "tdInitFreeSuffix")
        ((tdInitFreeSuffixSpec ws).withCost fun (_, _, cap) _ => 40 * (cap + 1)) :=
      (tdInitFreeSuffix_meets (hsdr "tdInitFreeSuffix" (fun _ => tdInitFreeSuffix)
        (by first | mem_step | simp [shrinkDriverMod]))).withCost_mono fun (_, _, cap) _ => by dsimp only; wr_omega
    have hinstM : Meets ws prog (idx "tdShrinkInstall")
        ((tdShrinkInstallSpec ws).withCost fun d _ => Kinst * (d.cap * (d.B * d.B) + 1)) :=
      tdShrinkInstall_meets
        (hsdr "tdShrinkInstall" (fun i => tdShrinkInstall (i "fill") (i "copy")
          (i "tdCopyRemapCap") (i "tdWidenBags") (i "tdInitFreeSuffix"))
          (by first | mem_step | simp [shrinkDriverMod]))
        hfillM hcopy hrem hwid hfree
    have hexM := tdExtractGraph_meets_unif (ws := ws) hge
    have hleanM := hleanUnif hw ha hadj hbfs hdb hdt hbin hli hs hsd hls hlean
    have hleanRec := tdLeanToShallow_reclaim hleanM
    have hp1M := dynShrinkPhase1_meets
      (hsdr "dynShrinkPhase1" (fun i => dynShrinkPhase1 (i "tdExtractGraph") (i "fill")
        (i "tdLeanToShallow") (i "tdShrinkInstall")) (by first | mem_step | simp [shrinkDriverMod]))
      hexM hfillM hleanRec hinstM
    have hbfsM : Meets ws prog (idx "tdBfsOrders")
        ((tdBfsOrdersSpec ws).withCost fun d _ => 140 * (d.ms + 1)) :=
      (tdBfsOrders_meets (hsdr "tdBfsOrders" (fun _ => tdBfsOrders)
        (by first | mem_step | simp [shrinkDriverMod]))).withCost_mono fun d _ => by wr_omega
    have hdepM := tdComputeDepths_meets_unif (ws := ws) hpe
    have hpl1M := tdPlaceEdge_meets_unif (ws := ws) ha ht hclC hpe
    have hplM : Meets ws prog (idx "tdPlaceAllEdges")
        ((tdPlaceAllEdgesSpec ws).withCost fun d _ =>
          (kTdPlaceEdge + 60) * (d.G0.m * (d.B + 1) + 1)) :=
      (tdPlaceAllEdges_meets
        (hsdr "tdPlaceAllEdges" (fun i => tdPlaceAllEdges (i "tdPlaceEdge"))
          (by first | mem_step | simp [shrinkDriverMod])) hpl1M).withCost_mono fun d _ => by
        have h1 : kTdPlaceEdge * (d.B + 1) + 60 ≤ (kTdPlaceEdge + 60) * (d.B + 1) := by wr_nlinarith
        have h2 := Nat.mul_le_mul_left d.G0.m h1
        wr_nlinarith
    have hupdM := tdUpdateTopList_meets_unif (ws := ws) ha ht hclC hpe hpr
    have hp2aM := dynShrinkPhase2a_meets
      (hsdr "dynShrinkPhase2a" (fun i => dynShrinkPhase2a (i "tdBfsOrders") (i "tdComputeDepths")
        (i "tdUpdateTopList") (i "tdPlaceAllEdges")) (by first | mem_step | simp [shrinkDriverMod]))
      hbfsM hdepM hupdM hplM
    have hclM := clRebuildBottomUp_meets_unif (ws := ws) ha ht hclC hclT hclA hclW hpd hpr
    have hwitM := witRebuildBottomUp_meets_unif (ws := ws) hpd hwa hwe hwp
    have hp2bM := dynShrinkPhase2b_meets
      (hsdr "dynShrinkPhase2b" (fun i => dynShrinkPhase2b (i "tdRebuildBottomUp")
        (i "witTdRebuildBottomUp")) (by first | mem_step | simp [shrinkDriverMod]))
      hclM hwitM
    exact dynShrink_meets hp_sh hp1M hp2aM hp2bM hfillM
  · -- Vacuous case (`ws = 0`, where `pActiveHdr + 36 < 2 ^ ws = 1` is impossible).
    refine ⟨_, hp_sh, fun d args st ω h hf c hpre => ?_⟩
    exfalso
    rcases hpre with ⟨_, hrest, _, _, _, _, _, _, hspec⟩
    rcases hspec with ⟨hpre1, _, _, _, _, _, _, hpre1', _⟩
    simp only [dynShrinkSpec, Assn.iSup_apply] at hpre1'
    obtain ⟨pActiveHdr, _, _, _, hprod⟩ := hpre1'
    rcases hprod with ⟨hL, _, _, _, _, _, _, hL', _⟩
    rcases hL' with ⟨hL1, _, _, _, _, _, _, hL1', _⟩
    rcases hL1' with ⟨hL2, _, _, _, _, _, _, hpure, _⟩
    have h36 : pActiveHdr + 36 < 2 ^ ws := (Assn.pure_apply.mp hpure).1.2.2.2.2.1
    wr_omega

end MinorDecomp.Dyn
