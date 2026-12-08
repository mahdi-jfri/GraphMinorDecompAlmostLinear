module

public import MinorDecomp.Dyn.WramImproveHeightUnbal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Single Height-Refinement Step (`dynImproveUnbalRefine`, `[Dyn2023, §6, Lemma 6.1]`)

Implements and verifies `dynImproveUnbalRefine`, which performs one height-refinement iteration
when `m < leanShrinkThreshLin` and `leanHeightLimitLin ≤ height(root)`:
1. Computes an unbalanced bottom-up prefix `W` via `dynImproveUnbalPrefix` into the tail `cap`
   words of the scratch arena (`pScr + scrSize - cap`), using the `refRefineScrWords` block at
   `pScr + 2 * (n + cap)` as scratch.
2. Refines `W` via `refRefine(b, pOutW, wLen, pScr)` and repacks the scratch arena.
3. Charges both calls against the potential drop `Φ(D) - Φ(D')` via
   `dynImprove_unbalLoop_correct` and `dynImprove_refine_pot_and_cost`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Opaque Heap-Splitting and Credit Helpers -/

section HeapAndCreditHelpers

/-- Opaque bundle of all `DynTDCoreHeap` arrays other than the header, `left`, `right`, `height`,
and `size`. -/
def dynImproveCoreRest {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  let A := witnessDTA (dynEllAut h.k) numColors φ
  Assn.list h.pPar a.par *
  Assn.list h.pBagLen a.bagLen *
  Assn.list h.pBag a.bag *
  Assn.list h.pEdges a.edges *
  Assn.list h.pDep a.dep *
  Assn.list h.pCmp a.cmp *
  Assn.list h.pTop a.top *
  Assn.list h.pClState a.clState *
  Assn.list h.pWitState a.witState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask A) *
  Assn.list h.pWitAcc (acceptTableList A) *
  Assn.list h.pFree a.freeStack

private lemma dynImproveCoreHeap_split {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ =
      Assn.list b h.toList *
      Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
      Assn.list h.pHeight a.height * Assn.list h.pSize a.size *
      dynImproveCoreRest h a s φ := by
  unfold DynTDCoreHeap dynImproveCoreRest; dsimp only; ac_rfl

/-- Opaque bundle of all `DynTDCoreHeap` arrays other than the header and `height`. -/
def dynImproveHeightRest {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pSize a.size * dynImproveCoreRest h a s φ

lemma dynImproveCoreHeap_splitH {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ =
      Assn.list b h.toList * Assn.list h.pHeight a.height *
      dynImproveHeightRest h a s φ := by
  rw [dynImproveCoreHeap_split]; unfold dynImproveHeightRest; ac_rfl

lemma dynImproveScrZero_of_fixed {h h' : DynHdr} (hf : h'.FixedEq h) :
    dynScrZeroWords h' = dynScrZeroWords h := by
  unfold dynScrZeroWords; rw [hf.1, hf.2.2.2.2.2.2.1]

lemma dynImproveFixed_pScr_scrSize {h h' : DynHdr} (hf : h'.FixedEq h) :
    h'.pScr = h.pScr ∧ h'.scrSize = h.scrSize := by
  rcases hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hpScr, hscrSz, -⟩
  exact ⟨hpScr.symm, hscrSz.symm⟩

lemma dynImproveFixed_pHeight {h h' : DynHdr} (hf : h'.FixedEq h) :
    h'.pHeight = h.pHeight := by
  rcases hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpH, -⟩
  exact hpH.symm

private lemma scr_split_three {pScr z0 refScr cap scrSize : ℕ}
    (hle : z0 + refScr + cap ≤ scrSize) :
    Assn.block (pScr + z0) (scrSize - z0) =
      Assn.block (pScr + z0) refScr *
      Assn.block (pScr + z0 + refScr) (scrSize - z0 - refScr - cap) *
      Assn.block (pScr + scrSize - cap) cap := by
  have h1 : scrSize - z0 = (refScr + (scrSize - z0 - refScr - cap)) + cap := by wr_omega
  have h2 : pScr + z0 + (refScr + (scrSize - z0 - refScr - cap)) = pScr + scrSize - cap := by wr_omega
  conv_lhs => rw [h1, Assn.block_add, Assn.block_add]
  rw [h2]

lemma dynImproveScr_split_shrink {pScr z0 shScr scrSize : ℕ}
    (hz : z0 ≤ shScr) (hsh : shScr ≤ scrSize) :
    Assn.block (pScr + z0) (scrSize - z0) =
      Assn.block (pScr + z0) (shScr - z0) *
      Assn.block (pScr + shScr) (scrSize - shScr) := by
  have h1 : scrSize - z0 = (shScr - z0) + (scrSize - shScr) := by wr_omega
  have h2 : pScr + z0 + (shScr - z0) = pScr + shScr := by wr_omega
  conv_lhs => rw [h1, Assn.block_add]
  rw [h2]

lemma dynImprove_credits_gc {H : Assn} {c_in c_out : ℤ} (hle : c_out ≤ c_in) :
    $ c_in * H ≤ ($ c_out * H) * Assn.gc := by
  rw [Assn.credits_sub c_in c_out]
  calc ($ c_out * $ (c_in - c_out)) * H = ($ c_out * H) * $ (c_in - c_out) := by ac_rfl
    _ ≤ ($ c_out * H) * Assn.gc := Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

lemma dynImprove_ret_credits_gc {H_in H_out : Assn} {c_in c_out : ℤ}
    (hH : H_in = H_out) (hle : c_out ≤ c_in) :
    $ c_in * H_in ≤ (H_out * $ c_out) * Assn.gc := by
  subst hH
  rw [Assn.credits_sub c_in c_out]
  calc ($ c_out * $ (c_in - c_out)) * H_in
      = (H_in * $ c_out) * $ (c_in - c_out) := by ac_rfl
    _ ≤ (H_in * $ c_out) * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

lemma dynImprove_pure_mul_of_true {P : Prop} {H : Assn} (hP : P) : ⌜P⌝ * H = H := by
  rw [show (⌜P⌝ : Assn) = 1 by simp [hP], one_mul]

end HeapAndCreditHelpers

/-! ## Section 2: Single Height-Refinement Step (`dynImproveUnbalRefine`) -/

section UnbalRefineStep

/-- One height-refinement iteration (`args = [b, pScr]`, `[Dyn2023, §6, Lemma 6.1]`):
reads array pointers and parameters from header `b`, computes an unbalanced bottom-up prefix `W`
into `pScr + scrSize - cap` using the `refRefineScrWords` block at `pScr + 2 * (n + cap)` as
scratch, and refines `W` via `refineP(b, pOutW, wLen, pScr)`. -/
wram_def dynImproveUnbalRefine (unbalP refineP : ℕ) (b, pScr) {
  n := mem[b]
  cap := mem[b + 6]
  root := mem[b + 8]
  shrinkT := mem[b + 9]
  heightC := mem[b + 11]
  pLeft := mem[b + 16]
  pRight := mem[b + 17]
  pHeight := mem[b + 22]
  pSize := mem[b + 23]
  scrSize := mem[b + 34]
  pSub := pScr + (n + cap) + (n + cap)
  pOutW := pScr + scrSize - cap
  wLen := unbalP(pLeft, pRight, pHeight, pSize, cap, root, heightC, shrinkT, pOutW, pSub)
  _r := refineP(b, pOutW, wLen, pScr)
  return 0
}

/-- Specification for one height-refinement step (`dynImproveUnbalRefine`): when
`d.m < leanShrinkThreshLin` and `leanHeightLimitLin ≤ height(root)`, drops `tdPotential` strictly
and returns `$ (K * (d.unit * Φ(D')) + overhead)` credits. -/
noncomputable def dynImproveUnbalRefineSpec (ws : ℕ) (C : ℕ → ℕ) (C' K overhead : ℕ) :
    Spec DynImproveIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      ⌜args = [b, d.hdr.pScr] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
        d.s.HasTreewidthAtMost d.k ∧
        C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
        d.hdr.scrSize = dynInitScrSize d.M d.k d.s.n ∧
        b + dynWsNeed d.M d.k d.numColors d.φ d.s.n < 2 ^ ws ∧
        d.hdr.pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        leanHeightLimitLin d.M d.k d.s.n ≤ d.D.tree.height d.D.tree.root⌝ *
      DynTDCoreHeap b d.hdr a d.s d.φ *
      Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)
  post := fun d args r =>
    ⨆ (b : ℕ) (h' : DynHdr) (a' : DynTDArrays)
      (m' : ℕ) (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ),
      ⌜args = [b, d.hdr.pScr] ∧ r = 0 ∧
        h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' d.s D' nid' ∧
        tdPotential (leanDynWidth d.k) D'.toRootedTD <
          tdPotential (leanDynWidth d.k) d.D.toRootedTD⌝ *
      DynTDCoreHeap b h' a' d.s d.φ *
      Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') *
      $ ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) + overhead : ℕ) : ℤ)

private lemma dynImprove_a_le_outW {ws numColors m M k c N hLim : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {aArr : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h aArr s D nid)
    (hc2 : 2 ≤ c)
    (hh1_le : seqH c (heightSeqLen c N) 1 ≤ hLim)
    (hh_ge : hLim ≤ D.tree.height D.tree.root)
    {Live : ℕ → Prop} {hs ns : List ℕ}
    (hloop : HiUnbalLoopLivePre ws Live
      ⟨h.cap, heightSeqLen c N,
        h.cap, h.cap, h.cap, aArr.left, aArr.right, aArr.height, aArr.size,
        hs, ns, ⟨[h.root], [1], []⟩⟩ m) :
    let a0 := heightSeqLen c N
    a0 ≤ (hiUnbalLoopModel h.cap a0 aArr.left aArr.right aArr.height aArr.size hs ns
      m ⟨[h.root], [1], []⟩).outW.length := by
  intro a0
  have ha_le_hLim : a0 ≤ hLim := by
    have h1 : a0 ≤ 2 ^ a0 := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ a0 ≤ c ^ a0 := Nat.pow_le_pow_left hc2 a0
    have h3 : c ^ a0 ≤ seqH c a0 1 := by
      unfold seqH; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    exact le_trans (le_trans (le_trans h1 h2) h3) hh1_le
  have hm_pos : 1 ≤ m := by
    have : 0 < m := by simpa using Fintype.card_pos_iff.mpr ⟨D.tree.root⟩
    wr_omega
  obtain ⟨m1, hm1⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by wr_omega⟩
  rw [hm1] at hloop ⊢
  dsimp only [hiUnbalLoopModel]
  have hpos : 0 < ([h.root] : List ℕ).length := by simp
  simp only [hpos, ↓reduceIte]
  dsimp only [HiUnbalLoopLivePre] at hloop
  simp only [hpos, ↓reduceIte] at hloop
  rcases hloop with ⟨hstep, hrem⟩
  dsimp only [HiUnbalStepLivePre] at hstep
  rcases hstep with ⟨_, _, htop_cap, _, _, _, _, _, _, _, _, hlp1, houtW_cap, _, hpush, _, _, _⟩
  simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero, List.length_nil,
    Nat.zero_add] at htop_cap hlp1 houtW_cap hpush
  wr_set stepIn0 : HiUnbalStepIn :=
    ⟨h.cap, a0, h.cap, h.cap, h.cap, aArr.left, aArr.right, aArr.height, aArr.size,
      hs, ns, ⟨[h.root], [1], []⟩⟩
  wr_set st1 := hiUnbalStepModel h.cap a0 aArr.left aArr.right aArr.height aArr.size hs ns
    ⟨[h.root], [1], []⟩
  have hst1_outW : st1.outW.length = aArr.height.getD h.root 0 := by
    dsimp only [st1, hiUnbalStepModel]
    split_ifs <;> simp only [List.length_append, List.length_nil, Nat.zero_add,
      List.length_singleton, Nat.sub_self, List.getD_cons_zero, hlp1]
  have hH_root : aArr.height.getD h.root 0 = D.tree.height D.tree.root := by
    have hroot_eq : h.root = nid D.tree.root := hv.clRep.root_eq
    rw [hroot_eq]; exact hv.clRep.height_eq D.tree.root
  have hst1_stN : st1.stN.length ≤ h.cap := by
    dsimp only [st1, hiUnbalStepModel]
    split_ifs
    · simp only [List.length_append, List.length_take, List.length_singleton, Nat.sub_self,
        List.getD_cons_zero]
      have hfp := List.length_filter_le
        (fun s => decide (hs.getD (1 + 1) 0 ≤ aArr.height.getD s 0 ∧
          aArr.size.getD s 0 < ns.getD (1 + 1) 0))
        (hiLongestPathModel h.cap aArr.left aArr.right aArr.height
          (aArr.height.getD h.root 0) h.root).2
      change (hiFilterPushModel _ _ _ _ _).length ≤ _ at hfp
      wr_omega
    · simp
  have hst1_stJ : st1.stJ.length ≤ h.cap := by
    dsimp only [st1, hiUnbalStepModel]
    split_ifs
    · simp only [List.length_append, List.length_take, List.length_replicate,
        List.length_singleton, Nat.sub_self, List.getD_cons_zero]
      have hfp := List.length_filter_le
        (fun s => decide (hs.getD (1 + 1) 0 ≤ aArr.height.getD s 0 ∧
          aArr.size.getD s 0 < ns.getD (1 + 1) 0))
        (hiLongestPathModel h.cap aArr.left aArr.right aArr.height
          (aArr.height.getD h.root 0) h.root).2
      change (hiFilterPushModel _ _ _ _ _).length ≤ _ at hfp
      wr_omega
    · simp
  have hst1_outW_le : st1.outW.length ≤ h.cap := by wr_omega
  have hb := hiUnbalLoopModel_bounds (d := stepIn0) m1 st1 hrem hst1_stN hst1_stJ hst1_outW_le
  have hgrow := hb.1
  dsimp only [stepIn0] at hgrow
  wr_omega

set_option maxHeartbeats 800000 in
theorem dynImproveUnbalRefine_meets {ws : ℕ} {prog : Program} {f unbalP refineP : ℕ}
    {C : ℕ → ℕ} {C' K_ref overhead K : ℕ}
    (hp : prog.procs[f]? = some (dynImproveUnbalRefine unbalP refineP))
    (hUnbal : ∀ Live : ℕ → Prop,
      Meets ws prog unbalP ((dynImproveUnbalPrefixSpec ws Live).withCost fun u _ =>
        130 * heightSeqLen u.heightC u.shrinkT + 520 * u.canonState.outW.length + 450))
    (hRef : Meets ws prog refineP ((refRefineSpec ws C C' K_ref).withCost fun r _ =>
      K_ref * r.credits))
    (hK : 4 * K_ref + overhead + 1900 ≤ K) :
    Meets ws prog f ((dynImproveUnbalRefineSpec ws C C' K overhead).withCost fun d _ =>
      K * (d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD)) := by
  have hK_ref_ok : 4 * K_ref + 2 * 650 + (overhead + 600) ≤ K := by wr_linarith [hK]
  sep_enter d with hv htw hC2 hscr_eq hws hpScr_ws hm_lt hh_ge
  have hM : 1 ≤ d.M := hv.one_le_M
  have hn_eq : d.hdr.n = d.s.n := hv.params.1
  have hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n := hv.params.2.2.2.2.2.2.1
  have hshT_eq : d.hdr.shrinkT = leanShrinkThreshLin d.M d.k d.s.n := hv.params.2.2.2.2.2.2.2.1
  have hhC_eq : d.hdr.heightC = leanHeightStepCLin d.M d.k d.s.n := hv.params.2.2.2.2.2.2.2.2.2.1
  have hlay := dynImprove_scr_layout hM hn_eq hcap_eq hscr_eq
  have hwsB := dynImprove_ws_bounds hM hn_eq hcap_eq hscr_eq hws hpScr_ws
  have hb36 : b + 36 < 2 ^ ws := hwsB.1
  have hpScr_scr_ws : d.hdr.pScr + d.hdr.scrSize + 256 < 2 ^ ws := hwsB.2.2.2.1
  have hscal_ws : leanHeightStepCLin d.M d.k d.s.n + leanHeightLimitLin d.M d.k d.s.n +
      4 * d.hdr.cap + 64 < 2 ^ ws := hwsB.2.2.2.2.1
  wr_set z0 := dynScrZeroWords d.hdr
  wr_set refScr := refRefineScrWords d.M d.k d.s.n with hrefScr_eq
  have hz0_eq : z0 = 2 * (d.hdr.n + d.hdr.cap) := rfl
  have hz_le : z0 ≤ d.hdr.scrSize := hlay.1
  have href_cap : z0 + refScr + d.hdr.cap ≤ d.hdr.scrSize := hlay.2.2.1
  -- Hide all heavy hypotheses in a `Unit → _` thunk before header loads so `sep_step` stays fast
  have hInit : Unit →
      DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
      d.s.HasTreewidthAtMost d.k ∧
      C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
      d.hdr.pScr + z0 + refRefineWordBound d.M d.k d.s.n < 2 ^ ws ∧
      d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
      leanHeightLimitLin d.M d.k d.s.n ≤ d.D.tree.height d.D.tree.root ∧
      leanHeightStepCLin d.M d.k d.s.n + leanHeightLimitLin d.M d.k d.s.n +
        4 * d.hdr.cap + 64 < 2 ^ ws ∧
      dynImproveUnbalScrWords (leanHeightStepCLin d.M d.k d.s.n)
        (leanShrinkThreshLin d.M d.k d.s.n) d.hdr.cap ≤ refScr ∧
      d.hdr.cap = dynCap d.M d.k d.s.n ∧
      d.hdr.shrinkT = leanShrinkThreshLin d.M d.k d.s.n ∧
      d.hdr.heightC = leanHeightStepCLin d.M d.k d.s.n ∧
      refScr = refRefineScrWords d.M d.k d.s.n :=
    fun () => ⟨hv, htw, hC2, hpScr_ws, hm_lt, hh_ge, hscal_ws, hlay.2.2.2,
      hcap_eq, hshT_eq, hhC_eq, hrefScr_eq⟩
  clear hlay hwsB hscr_eq hws hpScr_ws hv htw hC2 hm_lt hh_ge hscal_ws
    hcap_eq hshT_eq hhC_eq hrefScr_eq hn_eq hM
  clear_value refScr
  sep_apply (dynImproveCoreHeap_split b d.hdr a d.s d.φ)
  sep_apply (scr_split_three (pScr := d.hdr.pScr) href_cap)
  sep_words
  have hlen36 : d.hdr.toList.length = 36 := d.hdr.toList_length
  sep_step -- n := mem[b]
  sep_step -- cap := mem[b + 6]
  sep_step -- root := mem[b + 8]
  sep_step -- shrinkT := mem[b + 9]
  sep_step -- heightC := mem[b + 11]
  sep_step -- pLeft := mem[b + 16]
  sep_step -- pRight := mem[b + 17]
  sep_step -- pHeight := mem[b + 22]
  sep_step -- pSize := mem[b + 23]
  sep_step -- scrSize := mem[b + 34]
  rw [dynHdr_get_0] at hn; rw [dynHdr_get_6] at hcap; rw [dynHdr_get_8] at hroot
  rw [dynHdr_get_9] at hshrinkT; rw [dynHdr_get_11] at hheightC
  rw [dynHdr_get_16] at hpLeft; rw [dynHdr_get_17] at hpRight
  rw [dynHdr_get_22] at hpHeight; rw [dynHdr_get_23] at hpSize; rw [dynHdr_get_34] at hscrSize
  subst hn hcap hroot hshrinkT hheightC hpLeft hpRight hpHeight hpSize hscrSize
  have hz_ws : d.hdr.n + d.hdr.cap < 2 ^ ws := by wr_omega
  have hpSub1_ws : d.hdr.pScr + (d.hdr.n + d.hdr.cap) < 2 ^ ws := by wr_omega
  have hpSub_ws : d.hdr.pScr + (d.hdr.n + d.hdr.cap) + (d.hdr.n + d.hdr.cap) < 2 ^ ws := by wr_omega
  have hpEnd_ws : d.hdr.pScr + d.hdr.scrSize < 2 ^ ws := by wr_omega
  sep_step -- pSub := pScr + (n + cap) + (n + cap)
  sep_step -- pOutW := pScr + scrSize - cap
  have hpSub_eq : pSub = d.hdr.pScr + z0 := by wr_omega
  have hpOutW_eq : pOutW = d.hdr.pScr + d.hdr.scrSize - d.hdr.cap := by wr_omega
  -- Now unpack combinatorial facts and call `unbalP` and `refineP` directly via `SE.call_seq`
  obtain ⟨hv, htw, hC2, hpScr_ws, hm_lt, hh_ge, hscal_ws, hunb_le, hcap_eq, hshT_eq, hhC_eq, hrefScr_eq⟩ :=
    hInit ()
  wr_set c0 := leanHeightStepCLin d.M d.k d.s.n
  wr_set N0 := leanShrinkThreshLin d.M d.k d.s.n
  wr_set hLim0 := leanHeightLimitLin d.M d.k d.s.n
  wr_set a0 := heightSeqLen c0 N0
  wr_set Live : ℕ → Prop := fun x => ∃ v : Fin d.m, nid v = x
  have hc2 : 2 ≤ c0 := le_max_left 2 _
  have hN2 : 2 ≤ N0 := by
    have := leanShrinkThreshLin_pos d.M d.k d.s.n; unfold N0 leanShrinkThreshLin; wr_omega
  have hcap1 : 1 ≤ d.hdr.cap := by
    have := dynShrinkThreshLin_le_dynCap d.M d.k d.s.n
    rw [hcap_eq]; unfold N0 at hN2; wr_omega
  have hcorr_canon := dynImprove_unbalLoop_correct hv hm_lt hh_ge hscal_ws
    (dynImproveCanonSeqH_len c0 a0) (dynImproveCanonSeqN_len c0 a0)
    (fun i _ hia => dynImproveCanonSeq_getD c0 a0 i hia)
  obtain ⟨hc_lt_N, ha2, hseqN2_lt, hseqH2_le, hloop_canon, _, _, W_fin, hW_map, hW_ok, hW_claim⟩ :=
    hcorr_canon
  have ha_le_W : a0 ≤ (hiUnbalLoopModel d.hdr.cap a0 a.left a.right a.height a.size
      (dynImproveCanonSeqH c0 a0) (dynImproveCanonSeqN c0 a0) d.m ⟨[d.hdr.root], [1], []⟩).outW.length :=
    dynImprove_a_le_outW hv hc2 (le_max_left _ _) hh_ge hloop_canon
  have hN_le_cap : N0 ≤ d.hdr.cap := hcap_eq ▸ dynShrinkThreshLin_le_dynCap d.M d.k d.s.n
  have ha_le_cap : a0 ≤ d.hdr.cap := le_trans (heightSeqLen_le_N hc2 (by wr_omega)) hN_le_cap
  have hscal_ws' : c0 + hLim0 + 4 * d.hdr.cap + 64 < 2 ^ ws := hscal_ws
  have hseqH2_le' : seqH c0 a0 2 ≤ hLim0 := hseqH2_le
  have hseqN2_lt' : seqN c0 a0 2 < N0 := hseqN2_lt
  have hseq_ws : seqN c0 a0 2 + seqH c0 a0 2 + a0 + 32 < 2 ^ ws := by wr_omega
  have hcN_ws : c0 + N0 + 16 < 2 ^ ws := by wr_omega
  have hcap4_ws : d.hdr.cap + 4 < 2 ^ ws := by wr_omega
  wr_set unbIn : DynImproveUnbalPrefixIn :=
    ⟨d.hdr.cap, d.hdr.root, c0, N0, d.m, refScr, a.left, a.right, a.height, a.size⟩
  have hW_map_unb : W_fin.map nid = unbIn.canonState.outW.reverse := hW_map
  have hW_len_eq : W_fin.length = unbIn.canonState.outW.length := by
    have := congrArg List.length hW_map_unb
    simp only [List.length_map, List.length_reverse] at this
    exact this
  have hloop_unb : ∀ hs ns : List ℕ, hs.length = a0 + 1 → ns.length = a0 + 1 →
      (∀ i, 2 ≤ i → i ≤ a0 → hs.getD i 0 = seqH c0 a0 i ∧ ns.getD i 0 = seqN c0 a0 i) →
      HiUnbalLoopLivePre ws Live
        ⟨d.hdr.cap, a0, d.hdr.cap, d.hdr.cap, d.hdr.cap, a.left, a.right, a.height, a.size,
          hs, ns, ⟨[d.hdr.root], [1], []⟩⟩ d.m :=
    fun hs ns hhl hnl heq =>
      (dynImprove_unbalLoop_correct hv hm_lt hh_ge hscal_ws hhl hnl heq).2.2.2.2.1
  wr_set pOutW0 := d.hdr.pScr + d.hdr.scrSize - d.hdr.cap
  rw [hpSub_eq, hpOutW_eq, hhC_eq, hshT_eq]
  -- Call `unbalP(...)` directly via `SE.call_seq`
  wr_set unbCost : ℕ := 130 * a0 + 520 * unbIn.canonState.outW.length + 450
  wr_set cAfterUnb : ℤ := ((K * (d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD) : ℕ) : ℤ) -
      76 - (unbCost : ℤ)
  refine SE.call_seq (hUnbal Live) unbIn
      (Hs₁ := [Assn.list b d.hdr.toList, dynImproveCoreRest d.hdr a d.s d.φ,
        Assn.list d.hdr.pScr (List.replicate z0 0),
        Assn.block (d.hdr.pScr + z0 + refScr) (d.hdr.scrSize - z0 - refScr - d.hdr.cap)])
      (c₁ := cAfterUnb)
      (vs := [d.hdr.pLeft, d.hdr.pRight, d.hdr.pHeight, d.hdr.pSize, d.hdr.cap, d.hdr.root,
              c0, N0, pOutW0, d.hdr.pScr + z0])
      (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 10).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
                (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
                    (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
                      (EvalsArgs.cons ((EvalsTo.reg 13).congr_val rfl)
                        (EvalsArgs.cons ((EvalsTo.reg 12).congr_val rfl)
                          EvalsArgs.nil))))))))))
      ?_ (by simp) rfl fun wLen => ?_
  · simp only [Spec.withCost, dynImproveUnbalPrefixSpec, List.prod_cons, List.prod_nil, mul_one]
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le
        (le_iSup_of_le d.hdr.pLeft (le_iSup_of_le d.hdr.pRight (le_iSup_of_le d.hdr.pHeight
          (le_iSup_of_le d.hdr.pSize (le_iSup_of_le pOutW0 (le_iSup_of_le (d.hdr.pScr + z0) le_rfl))))))
        le_rfl) le_rfl)
    have hPre1 : [d.hdr.pLeft, d.hdr.pRight, d.hdr.pHeight, d.hdr.pSize, d.hdr.cap, d.hdr.root,
          c0, N0, pOutW0, d.hdr.pScr + z0] =
        [d.hdr.pLeft, d.hdr.pRight, d.hdr.pHeight, d.hdr.pSize, unbIn.cap, unbIn.root,
          unbIn.heightC, unbIn.shrinkT, pOutW0, d.hdr.pScr + z0] ∧
        2 ≤ unbIn.heightC ∧ 2 ≤ unbIn.shrinkT ∧ 2 ≤ heightSeqLen unbIn.heightC unbIn.shrinkT ∧
        1 ≤ unbIn.cap ∧
        dynImproveUnbalScrWords unbIn.heightC unbIn.shrinkT unbIn.cap ≤ unbIn.scrWords ∧
        unbIn.heightC + unbIn.shrinkT + 16 < 2 ^ ws ∧
        seqN unbIn.heightC (heightSeqLen unbIn.heightC unbIn.shrinkT) 2 +
          seqH unbIn.heightC (heightSeqLen unbIn.heightC unbIn.shrinkT) 2 +
          heightSeqLen unbIn.heightC unbIn.shrinkT + 32 < 2 ^ ws ∧
        d.hdr.pScr + z0 + unbIn.scrWords < 2 ^ ws ∧
        pOutW0 + unbIn.cap ≤ 2 ^ ws ∧
        unbIn.cap + 4 < 2 ^ ws ∧
        (∀ hs ns : List ℕ, hs.length = heightSeqLen unbIn.heightC unbIn.shrinkT + 1 →
          ns.length = heightSeqLen unbIn.heightC unbIn.shrinkT + 1 →
          (∀ i, 2 ≤ i → i ≤ heightSeqLen unbIn.heightC unbIn.shrinkT →
            hs.getD i 0 = seqH unbIn.heightC (heightSeqLen unbIn.heightC unbIn.shrinkT) i ∧
            ns.getD i 0 = seqN unbIn.heightC (heightSeqLen unbIn.heightC unbIn.shrinkT) i) →
          HiUnbalLoopLivePre ws Live
            ⟨unbIn.cap, heightSeqLen unbIn.heightC unbIn.shrinkT, unbIn.cap, unbIn.cap, unbIn.cap,
              unbIn.leftList, unbIn.rightList, unbIn.heightList, unbIn.sizeList,
              hs, ns, ⟨[unbIn.root], [1], []⟩⟩ unbIn.fuel) :=
      ⟨rfl, hc2, hN2, ha2, hcap1, hunb_le, hcN_ws, hseq_ws,
        by dsimp only [unbIn]; wr_omega, by dsimp only [unbIn]; wr_omega, hcap4_ws, hloop_unb⟩
    rw [dynImprove_pure_mul_of_true hPre1]
    rw [show unbIn.leftList = a.left from rfl, show unbIn.rightList = a.right from rfl,
      show unbIn.heightList = a.height from rfl, show unbIn.sizeList = a.size from rfl,
      show unbIn.cap = d.hdr.cap from rfl, show unbIn.scrWords = refScr from rfl,
      show (130 * heightSeqLen unbIn.heightC unbIn.shrinkT + 520 * unbIn.canonState.outW.length + 450 : ℕ) =
        unbCost from rfl]
    rw [show ((K * (d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD) : ℕ) : ℤ) - 76 =
        (unbCost : ℤ) + cAfterUnb by dsimp only [cAfterUnb]; ring,
      Assn.credits_add]
    generalize dynImproveCoreRest d.hdr a d.s d.φ = Hrest
    exact le_of_eq (by ac_rfl)
  · -- Call `refineP(b, pOutW, wLen, pScr)` directly via `SE.call_seq`
    simp only [List.set_cons_succ, List.set_cons_zero]
    wr_set refIn : RefRefineIn := ⟨d.numColors, d.φ, d.s, d.M, d.k, d.m, d.D, W_fin, d.hdr⟩
    wr_set cRem0 : ℤ := cAfterUnb -
        ↑(argsSize [Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 10, Expr.reg 3, Expr.reg 4,
          Expr.reg 6, Expr.reg 5, Expr.reg 13, Expr.reg 12] + 2) -
        ((K_ref * refIn.credits : ℕ) : ℤ)
    refine SE.call_seq hRef refIn
        (Hs₁ := [Assn.block (d.hdr.pScr + z0 + refScr) (d.hdr.scrSize - z0 - refScr - d.hdr.cap),
          Assn.block (pOutW0 + unbIn.canonState.outW.length) (d.hdr.cap - unbIn.canonState.outW.length)])
        (c₁ := cRem0)
        (vs := [b, pOutW0, wLen, d.hdr.pScr])
        (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 13).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 14).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl) EvalsArgs.nil))))
        ?_ (by simp) rfl fun v => ?_
    · simp only [Spec.withCost, dynImproveUnbalPrefixSpec, refRefineSpec, List.cons_append,
        List.nil_append, List.prod_cons, List.prod_nil, mul_one, Assn.mul_iSup]
      refine iSup_le fun pL₁ => iSup_le fun pR₁ => iSup_le fun pH₁ => iSup_le fun pS₁ =>
        iSup_le fun pO₁ => iSup_le fun pScr₁ => ?_
      rw [show ∀ (A B C D E P H1 H2 H3 H4 H5 H6 H7 : Assn),
          A * (B * (C * (D * (E * (P * H1 * H2 * H3 * H4 * H5 * H6 * H7))))) =
          P * (A * B * C * D * E * H1 * H2 * H3 * H4 * H5 * H6 * H7) from
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by ac_rfl, Assn.pure_mul_le]
      rintro ⟨harg1_eq, hwLen_eq⟩
      have hptrs : pL₁ = d.hdr.pLeft ∧ pR₁ = d.hdr.pRight ∧ pH₁ = d.hdr.pHeight ∧
          pS₁ = d.hdr.pSize ∧ pO₁ = pOutW0 ∧ pScr₁ = d.hdr.pScr + z0 := by
        injection harg1_eq with e1 r1; injection r1 with e2 r2; injection r2 with e3 r3
        injection r3 with e4 r4; injection r4 with _ r5; injection r5 with _ r6
        injection r6 with _ r7; injection r7 with _ r8; injection r8 with e9 r9
        injection r9 with e10
        exact ⟨e1.symm, e2.symm, e3.symm, e4.symm, e9.symm, e10.symm⟩
      rcases hptrs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hwLen_W : wLen = W_fin.length := by rw [hwLen_eq, hW_len_eq]
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le
          (le_iSup_of_le b (le_iSup_of_le pOutW0 (le_iSup_of_le d.hdr.pScr
            (le_iSup_of_le a (le_iSup_of_le nid le_rfl))))) le_rfl) le_rfl)
      have hPre2 : [b, pOutW0, wLen, d.hdr.pScr] = [b, pOutW0, refIn.W.length, d.hdr.pScr] ∧
          RefDynValid refIn.M refIn.k refIn.φ refIn.hdr a refIn.s refIn.D nid refIn.W.toFinset ∧
          RefPrefixOk refIn.D refIn.W ∧
          refIn.m < leanShrinkThreshLin refIn.M refIn.k refIn.s.n ∧
          TreewidthAtMost refIn.s.adj (Finset.range refIn.s.n) refIn.k ∧
          C (2 * refIn.k + 3) + C' * (2 * refIn.k + 2) ≤ refIn.M ∧
          d.hdr.pScr + dynScrZeroWords refIn.hdr + refRefineWordBound refIn.M refIn.k refIn.s.n < 2 ^ ws :=
        ⟨by rw [hwLen_W], RefDynValid.of_core hv W_fin.toFinset, hW_ok, hm_lt,
          dynImproveHasTreewidthAtMost_to_tw htw, hC2, hpScr_ws⟩
      rw [dynImprove_pure_mul_of_true hPre2]
      rw [show refIn.hdr = d.hdr from rfl, show refIn.s = d.s from rfl, show refIn.φ = d.φ from rfl,
        show refIn.W = W_fin from rfl, show refIn.M = d.M from rfl, show refIn.k = d.k from rfl,
        dynImproveCoreHeap_split b d.hdr a d.s d.φ, hW_map_unb]
      rw [show unbIn.leftList = a.left from rfl, show unbIn.rightList = a.right from rfl,
        show unbIn.heightList = a.height from rfl, show unbIn.sizeList = a.size from rfl,
        show unbIn.cap = d.hdr.cap from rfl, show unbIn.scrWords = refScr from rfl,
        show dynScrZeroWords d.hdr = z0 from rfl, ← hrefScr_eq]
      rw [show cAfterUnb -
            ↑(argsSize [Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 10, Expr.reg 3, Expr.reg 4,
              Expr.reg 6, Expr.reg 5, Expr.reg 13, Expr.reg 12] + 2) =
          ((K_ref * refIn.credits : ℕ) : ℤ) + cRem0 by dsimp only [cRem0]; ring,
        Assn.credits_add]
      generalize dynImproveCoreRest d.hdr a d.s d.φ = Hrest
      exact le_of_eq (by ac_rfl)
    · refine SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl ?_
      simp only [Spec.withCost, refRefineSpec, List.cons_append, List.nil_append, List.prod_cons,
        List.prod_nil, mul_one, Assn.mul_iSup]
      refine iSup_le fun b₁ => iSup_le fun pW₁ => iSup_le fun pScr₁ => iSup_le fun nid₁ =>
        iSup_le fun h' => iSup_le fun a' => iSup_le fun m' => iSup_le fun D' => iSup_le fun nid' => ?_
      rw [show ∀ (A B C P H1 H2 H3 H4 H5 : Assn),
          A * (B * (C * (P * H1 * H2 * H3 * H4 * H5))) = P * (A * B * C * H1 * H2 * H3 * H4 * H5) from
        fun _ _ _ _ _ _ _ _ _ => by ac_rfl, Assn.pure_mul_le]
      rintro ⟨harg_eq, rfl, hfix, hv', hD_rtd, hdrop⟩
      have hargs_eq : b = b₁ ∧ pOutW0 = pW₁ ∧ d.hdr.pScr = pScr₁ := by
        injection harg_eq with h1 h2; injection h2 with h3 h4; injection h4 with _ h5
        injection h5 with h6
        exact ⟨h1, h3, h6⟩
      rcases hargs_eq with ⟨rfl, rfl, rfl⟩
      dsimp only [refIn] at hfix hv' hD_rtd hdrop
      have hpOutW_repack :
          Assn.list pOutW0 (W_fin.map nid₁) *
            Assn.block (pOutW0 + unbIn.canonState.outW.length) (d.hdr.cap - unbIn.canonState.outW.length) ≤
          Assn.block pOutW0 d.hdr.cap := by
        have hlen_le : unbIn.canonState.outW.length ≤ d.hdr.cap := by
          have h1 := Finset.card_le_univ W_fin.toFinset
          rw [Fintype.card_fin, List.toFinset_card_of_nodup hW_ok.nodup] at h1
          wr_omega
        have h1 : Assn.list pOutW0 (W_fin.map nid₁) ≤ Assn.block pOutW0 unbIn.canonState.outW.length :=
          Assn.list_le_block (by rw [List.length_map, hW_len_eq])
        calc _ ≤ Assn.block pOutW0 unbIn.canonState.outW.length *
                Assn.block (pOutW0 + unbIn.canonState.outW.length) (d.hdr.cap - unbIn.canonState.outW.length) :=
              Assn.mul_le_mul_of_le h1 le_rfl
          _ = Assn.block pOutW0 d.hdr.cap := by
              rw [← Assn.block_add, show unbIn.canonState.outW.length + (d.hdr.cap - unbIn.canonState.outW.length) =
                d.hdr.cap by wr_omega]
      have hW_card_eq : W_fin.toFinset.card = unbIn.canonState.outW.length := by
        rw [List.toFinset_card_of_nodup hW_ok.nodup, hW_len_eq]
      have hW_ne : 1 ≤ W_fin.toFinset.card := by
        have : 0 < W_fin.length := List.length_pos_iff.mpr hW_ok.ne
        rw [List.toFinset_card_of_nodup hW_ok.nodup]; wr_omega
      have hpot := dynImprove_refine_pot_and_cost
        (Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates)
        (K_ref := K_ref) (K_unb := 650) (overhead := overhead + 600) (K := K)
        hW_ne hW_claim hdrop hK_ref_ok
      have hpot_lt : tdPotential (leanDynWidth d.k) D'.toRootedTD <
          tdPotential (leanDynWidth d.k) d.D.toRootedTD := hpot.1
      have hpot_cost := hpot.2
      have hu_eq : d.unit = refRefineUnit d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates := by
        rw [DynImproveIn.unit]
      have href_u_eq : refIn.unit = d.unit := (d.unit_eq_ref W_fin).symm
      have href_cr_eq : refIn.credits = d.unit * (tdPotential (leanDynWidth d.k) d.D.toRootedTD +
          refRefineWork d.M d.k d.D.toRootedTD W_fin.toFinset) := by
        unfold RefRefineIn.credits; rw [href_u_eq]
      have hK_split : K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) =
          K_ref * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) +
          (K - K_ref) * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (by wr_linarith [hK])]
      have hunb_cost_le : unbCost ≤ 650 * (W_fin.toFinset.card + 1) + 450 := by
        have haW : a0 ≤ unbIn.canonState.outW.length := ha_le_W
        dsimp only [unbCost]; wr_linarith [haW, hW_card_eq]
      have hz'_eq : dynScrZeroWords h' = z0 := dynImproveScrZero_of_fixed hfix
      obtain ⟨hpScr'_eq, hscrSz'_eq⟩ := dynImproveFixed_pScr_scrSize hfix
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup_of_le b (le_iSup_of_le h' (le_iSup_of_le a' (le_iSup_of_le m'
          (le_iSup_of_le D' (le_iSup_of_le nid' le_rfl)))))) le_rfl)
      rw [hz'_eq, hpScr'_eq, hscrSz'_eq]
      have hP : [b, d.hdr.pScr] = [b, d.hdr.pScr] ∧ (0 : ℕ) = 0 ∧
          h'.FixedEq d.hdr ∧ DynTDCoreValid d.M d.k d.φ h' a' d.s D' nid' ∧
          tdPotential (leanDynWidth d.k) D'.toRootedTD <
            tdPotential (leanDynWidth d.k) d.D.toRootedTD :=
        ⟨rfl, rfl, hfix, hv', hpot_lt⟩
      dsimp only [Outcome.value]
      rw [dynImprove_pure_mul_of_true hP]
      rw [show refIn.hdr = d.hdr from rfl, show refIn.s = d.s from rfl, show refIn.φ = d.φ from rfl,
        show refIn.W = W_fin from rfl, show refIn.M = d.M from rfl, show refIn.k = d.k from rfl,
        show dynScrZeroWords d.hdr = z0 from rfl, ← hrefScr_eq, href_u_eq]
      have hscr_back :
          Assn.block (d.hdr.pScr + z0) refScr *
            Assn.block (d.hdr.pScr + z0 + refScr) (d.hdr.scrSize - z0 - refScr - d.hdr.cap) *
            (Assn.list pOutW0 (W_fin.map nid₁) *
              Assn.block (pOutW0 + unbIn.canonState.outW.length) (d.hdr.cap - unbIn.canonState.outW.length)) ≤
          Assn.block (d.hdr.pScr + z0) (d.hdr.scrSize - z0) := by
        calc _ ≤ Assn.block (d.hdr.pScr + z0) refScr *
                Assn.block (d.hdr.pScr + z0 + refScr) (d.hdr.scrSize - z0 - refScr - d.hdr.cap) *
                Assn.block pOutW0 d.hdr.cap := Assn.mul_le_mul_of_le le_rfl hpOutW_repack
          _ = Assn.block (d.hdr.pScr + z0) (d.hdr.scrSize - z0) := (scr_split_three href_cap).symm
      have hstep1 :
          $ (cRem0 - ↑(argsSize [Expr.reg 0, Expr.reg 13, Expr.reg 14, Expr.reg 1] + 2) - 2) *
            Assn.block (d.hdr.pScr + z0 + refScr) (d.hdr.scrSize - z0 - refScr - d.hdr.cap) *
            Assn.block (pOutW0 + unbIn.canonState.outW.length) (d.hdr.cap - unbIn.canonState.outW.length) *
            DynTDCoreHeap b h' a' d.s d.φ *
            Assn.list pOutW0 (W_fin.map nid₁) *
            Assn.list d.hdr.pScr (List.replicate z0 0) *
            Assn.block (d.hdr.pScr + z0) refScr *
            $ ((K_ref * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) ≤
          $ (cRem0 - ↑(argsSize [Expr.reg 0, Expr.reg 13, Expr.reg 14, Expr.reg 1] + 2) - 2 +
              ((K_ref * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)) *
            (DynTDCoreHeap b h' a' d.s d.φ *
              Assn.list d.hdr.pScr (List.replicate z0 0) *
              Assn.block (d.hdr.pScr + z0) (d.hdr.scrSize - z0)) := by
        generalize DynTDCoreHeap b h' a' d.s d.φ = Hcore
        rw [Assn.credits_add]
        calc _ = ($ (cRem0 - ↑(argsSize [Expr.reg 0, Expr.reg 13, Expr.reg 14, Expr.reg 1] + 2) - 2) *
                $ ((K_ref * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)) *
              (Hcore * Assn.list d.hdr.pScr (List.replicate z0 0) *
                (Assn.block (d.hdr.pScr + z0) refScr *
                  Assn.block (d.hdr.pScr + z0 + refScr) (d.hdr.scrSize - z0 - refScr - d.hdr.cap) *
                  (Assn.list pOutW0 (W_fin.map nid₁) *
                    Assn.block (pOutW0 + unbIn.canonState.outW.length) (d.hdr.cap - unbIn.canonState.outW.length)))) := by
              ac_rfl
          _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hscr_back)
      refine le_trans hstep1 (dynImprove_ret_credits_gc rfl ?_)
      dsimp only [cRem0, cAfterUnb]
      rw [href_cr_eq]
      rw [← hu_eq] at hpot_cost
      have h1 : ((K_ref * (d.unit * (tdPotential (leanDynWidth d.k) d.D.toRootedTD +
            refRefineWork d.M d.k d.D.toRootedTD W_fin.toFinset)) : ℕ) : ℤ) +
          ((650 * (W_fin.toFinset.card + 1) + (overhead + 600) : ℕ) : ℤ) +
          (((K - K_ref) * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) ≤
          ((K * (d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD) : ℕ) : ℤ) := by
        exact_mod_cast hpot_cost
      have h2 : ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) =
          ((K_ref * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) +
          (((K - K_ref) * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) := by
        exact_mod_cast hK_split
      have h3 : (unbCost : ℤ) ≤ ((650 * (W_fin.toFinset.card + 1) + 450 : ℕ) : ℤ) := by
        exact_mod_cast hunb_cost_le
      have h4 : argsSize [Expr.reg 0, Expr.reg 13, Expr.reg 14, Expr.reg 1] = 4 := rfl
      have h5 : argsSize [Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 10, Expr.reg 3, Expr.reg 4,
          Expr.reg 6, Expr.reg 5, Expr.reg 13, Expr.reg 12] = 10 := rfl
      rw [h4, h5]
      push_cast at h1 h2 h3 ⊢
      wr_linarith [h1, h2, h3]

end UnbalRefineStep

end MinorDecomp.Dyn
