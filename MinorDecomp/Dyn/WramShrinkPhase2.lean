module

public import MinorDecomp.Dyn.WramShrinkReclaim
public import MinorDecomp.Dyn.WramShrinkRebuild

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shrinking Driver Phase 2 (`dynShrinkPhase2a`, `dynShrinkPhase2b`, `[Dyn2023, Lemma 3.9]`)

Assembles the second half of `dynShrink` in two straight-line Word-RAM phases:

* **`dynShrinkPhase2a`:** computes top-down and bottom-up BFS orders (`tdBfsOrders`), depths
  (`tdComputeDepths`), vertex `top` pointers (`tdUpdateTopList`), and bag edge matrices
  (`tdPlaceAllEdges`) in time `O_{M, k, numColors, |φ|}(n + 1)`.
* **`dynShrinkPhase2b`:** recomputes tree stats (`height`, `size`, `cmpsize`), closure automaton
  states (`tdRebuildBottomUp`), and witness automaton states (`witTdRebuildBottomUp`) along the
  bottom-up order in time `O_{M, k, numColors, |φ|}(n + 1)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Phase 2a (`dynShrinkPhase2a`) -/

/-- Phase 2a of `dynShrink`: computes top-down and bottom-up BFS orders (`tdBfsOrders`), depths
(`tdComputeDepths`), vertex `top` pointers (`tdUpdateTopList`), and bag edge matrices
(`tdPlaceAllEdges`). -/
wram_def dynShrinkPhase2a (bfsP depP updTopP placeAllP : ℕ) (pActiveHdr, pG, mG, pTopOrd) {
  B := mem[pActiveHdr + 4]
  cap := mem[pActiveHdr + 6]
  ms := mem[pActiveHdr + 7]
  root := mem[pActiveHdr + 8]
  pPar := mem[pActiveHdr + 15]
  pLeft := mem[pActiveHdr + 16]
  pRight := mem[pActiveHdr + 17]
  pBagLen := mem[pActiveHdr + 18]
  pBag := mem[pActiveHdr + 19]
  pEdges := mem[pActiveHdr + 20]
  pDep := mem[pActiveHdr + 21]
  pTop := mem[pActiveHdr + 25]
  pBotOrd := pTopOrd + cap
  _r1 := bfsP(root, ms, cap, pLeft, pRight, pTopOrd, pBotOrd)
  _r2 := depP(pTopOrd, ms, pPar, pDep, cap)
  _r3 := updTopP(pPar, pBagLen, pBag, pTop, pTopOrd, ms, cap, B)
  _r4 := placeAllP(pG + 2, mG, pTop, pDep, pBagLen, pBag, pEdges, B)
  return 0
}

structure ShrinkPhase2aIn where
  numColors : ℕ
  ms : ℕ
  M : ℕ
  k : ℕ
  φ : MSO2Formula numColors
  h' : DynHdr
  s : ColoredGraph numColors
  G0 : Graph
  D_out : RootedTD (Fin ms)
  hD_out : D_out.IsRootedTD s.adj (Finset.range s.n)
  par' : List ℕ
  left' : List ℕ
  right' : List ℕ
  bl' : List ℕ
  bag' : List ℕ
  dep0 : List ℕ
  top0 : List ℕ

def dynShrinkPhase2aSpec (ws : ℕ) : Spec ShrinkPhase2aIn where
  pre := fun d args =>
    ⨆ (pActiveHdr : ℕ) (pG : ℕ) (pTopOrd : ℕ),
      ⌜args = [pActiveHdr, pG, d.G0.m, pTopOrd] ∧
        d.h'.ParamsMatch d.M d.k d.numColors (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.s.n ∧
        d.h'.mLive = d.ms ∧ d.h'.root = d.D_out.tree.root.1 ∧
        d.G0.IsSimple ∧ d.G0.adj = d.s.adj ∧ d.G0.n = d.s.n ∧ d.G0.m ≤ d.k * d.s.n ∧
        d.D_out.WidthAtMost (leanDynWidth d.k) ∧
        FlatBinTree d.ms d.h'.cap d.D_out d.par' d.left' d.right' ∧
        d.bl'.length = d.h'.cap ∧ d.bag'.length = d.h'.cap * d.h'.B ∧
        d.dep0.length = d.h'.cap ∧ d.top0.length = d.s.n ∧
        (∀ x : Fin d.ms, d.bl'.getD x.1 0 = (d.D_out.bag x).card ∧
          flatRow d.bag' d.h'.B x.1 = encodeBagRow d.h'.B (d.D_out.bag x)) ∧
        pActiveHdr + 36 < 2 ^ ws ∧ pG + 2 < 2 ^ ws ∧
        pTopOrd + 2 * d.h'.cap < 2 ^ ws ∧
        dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws⌝ *
      Assn.list pActiveHdr d.h'.toList *
      Assn.list (pG + 2) (flatPairs d.G0.edges) *
      Assn.list d.h'.pPar d.par' * Assn.list d.h'.pLeft d.left' * Assn.list d.h'.pRight d.right' *
      Assn.list d.h'.pBagLen d.bl' * Assn.list d.h'.pBag d.bag' *
      Assn.list d.h'.pEdges (List.replicate (d.h'.cap * (d.h'.B * d.h'.B)) 0) *
      Assn.list d.h'.pDep d.dep0 * Assn.list d.h'.pTop d.top0 *
      Assn.block pTopOrd d.h'.cap * Assn.block (pTopOrd + d.h'.cap) d.h'.cap
  post := fun d args o =>
    ⨆ (pActiveHdr : ℕ) (pG : ℕ) (pTopOrd : ℕ)
      (dep' : List ℕ) (top' : List ℕ) (edges' : List ℕ),
      let topOrd := bfsQueueRun d.h'.cap d.left' d.right' d.D_out.tree.root.1 d.ms
      let botOrd := topOrd.reverse
      let AT := annotatedOfRootedTD d.D_out d.hD_out
      ⌜args = [pActiveHdr, pG, d.G0.m, pTopOrd] ∧ o = 0 ∧
        dep'.length = d.h'.cap ∧ top'.length = d.s.n ∧
        edges'.length = d.h'.cap * (d.h'.B * d.h'.B) ∧
        (∀ v : Fin d.ms, dep'.getD v.1 0 = d.D_out.tree.depth v) ∧
        (∀ u (hu : u < d.s.n), top'.getD u d.h'.cap = (d.D_out.topNode d.hD_out (Finset.mem_range.mpr hu)).1) ∧
        (∀ v : Fin d.ms, flatRow edges' (d.h'.B * d.h'.B) v.1 =
          encodeClAdj d.h'.B (bagFinGraph (AT.bag v) (AT.edges v)))⌝ *
      Assn.list pActiveHdr d.h'.toList *
      Assn.list (pG + 2) (flatPairs d.G0.edges) *
      Assn.list d.h'.pPar d.par' * Assn.list d.h'.pLeft d.left' * Assn.list d.h'.pRight d.right' *
      Assn.list d.h'.pBagLen d.bl' * Assn.list d.h'.pBag d.bag' *
      Assn.list d.h'.pEdges edges' *
      Assn.list d.h'.pDep dep' * Assn.list d.h'.pTop top' *
      Assn.block pTopOrd d.h'.cap *
      Assn.list (pTopOrd + d.h'.cap) botOrd *
      Assn.block (pTopOrd + d.h'.cap + d.ms) (d.h'.cap - d.ms)

private lemma phase2a_word_bounds {ws M k numColors n mG : ℕ} {φ : MSO2Formula numColors}
    (hmG : mG ≤ k * n)
    (hwb : dynShrinkWordBound M k numColors φ n < 2 ^ ws) :
    let cap := dynCap M k n
    let B := dynBagCap k
    cap * (B * B) + 4 * cap + 4 * n + 2 * mG + B + 512 < 2 ^ ws ∧
    cap * B ≤ cap * (B * B) ∧ 19 ≤ B ∧ B ≤ B * B := by
  have hwb_ge : dynShrinkScrWords M k n + dynCap M k n * (dynBagCap k * dynBagCap k) +
      4 * dynCap M k n + 4 * n + 512 ≤ dynShrinkWordBound M k numColors φ n := by
    unfold dynShrinkWordBound; dsimp only; wr_omega
  have h2m_scr : 2 * mG + dynBagCap k ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords; dsimp only; wr_omega
  have hB19 : 19 ≤ dynBagCap k := dynBagCap_ge_19 k
  have hBB : dynBagCap k ≤ dynBagCap k * dynBagCap k := Nat.le_mul_self _
  have hcapB : dynCap M k n * dynBagCap k ≤ dynCap M k n * (dynBagCap k * dynBagCap k) :=
    Nat.mul_le_mul_left _ hBB
  dsimp only
  exact ⟨by wr_omega, hcapB, hB19, hBB⟩

private lemma phase2a_credit_bound {M k numColors n cap B ms mG Kbfs Kdep Kupd Kpl : ℕ}
    {φ : MSO2Formula numColors}
    (hcap : cap = dynCap M k n) (hB : B = dynBagCap k) (hms : ms ≤ cap) (hmG : mG ≤ k * n) :
    Kbfs * (ms + 1) + Kdep * (ms + 1) +
      Kupd * (ms * (B * B + 1) + 1) + Kpl * (mG * (B + 1) + 1) + 200 ≤
    (Kbfs + Kdep + Kupd + Kpl + 250) * ((n + 1) * dynShrinkCostConst M k numColors φ) := by
  wr_set CC := dynShrinkCostConst M k numColors φ
  wr_set X := (n + 1) * CC
  have hcap_lin : cap ≤ dynCapFactor M k * (n + 1) := hcap ▸ dynCap_le_factor_mul M k n
  have hCC_cap : cap * (B * B + 1) + 1 ≤ X := by
    rw [hB]; unfold X CC dynShrinkCostConst; dsimp only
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
  have hms1_le : ms + 1 ≤ X := by
    have : ms + 1 ≤ cap * (B * B + 1) + 1 := by
      have := Nat.le_mul_of_pos_right cap (show 0 < B * B + 1 by wr_omega)
      wr_omega
    exact le_trans this hCC_cap
  have hupd_le : ms * (B * B + 1) + 1 ≤ X :=
    le_trans (by have := Nat.mul_le_mul_right (B * B + 1) hms; wr_omega) hCC_cap
  have hpl_le : mG * (B + 1) + 1 ≤ X := by
    have h1 : mG * (B + 1) ≤ (k * (n + 1)) * (B + 1) :=
      Nat.mul_le_mul_right _ (le_trans hmG (Nat.mul_le_mul_left k (Nat.le_succ n)))
    have h2 : (k * (n + 1)) * (B + 1) = (n + 1) * (k * (B + 1)) := by ring
    have h3 : k * (B + 1) + 1 ≤ CC := by
      rw [hB]; unfold CC dynShrinkCostConst; dsimp only
      have hCF : 1 ≤ dynCapFactor M k := by
        unfold dynCapFactor; dsimp only; exact Nat.mul_pos (by wr_omega) (by wr_omega)
      have hkB : k ≤ dynBagCap k := by unfold dynBagCap dynEllAut leanDynWidth; wr_omega
      have hmul1 : k * (dynBagCap k + 1) ≤ dynBagCap k * dynBagCap k + dynBagCap k := by
        have := Nat.mul_le_mul_right (dynBagCap k + 1) hkB
        have : dynBagCap k * (dynBagCap k + 1) = dynBagCap k * dynBagCap k + dynBagCap k := by ring
        wr_omega
      have hmul2 : dynBagCap k * dynBagCap k + dynBagCap k ≤
          dynBagCap k * dynBagCap k + clEvalCost (leanSmallClosureC k) (dynEllAut k) +
          witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 16 := by
        unfold dynBagCap; wr_omega
      have := Nat.mul_le_mul hCF hmul2
      wr_omega
    have h4 := Nat.mul_le_mul_left (n + 1) h3
    have h5 : (n + 1) * (k * (B + 1) + 1) = (n + 1) * (k * (B + 1)) + (n + 1) := by ring
    wr_omega
  have hX1 : 1 ≤ X := by
    have hCC1 : 1 ≤ CC := by unfold CC dynShrinkCostConst; dsimp only; wr_omega
    exact Nat.mul_pos (Nat.succ_pos n) hCC1
  have h1 := Nat.mul_le_mul_left Kbfs hms1_le
  have h2 := Nat.mul_le_mul_left Kdep hms1_le
  have h3 := Nat.mul_le_mul_left Kupd hupd_le
  have h4 := Nat.mul_le_mul_left Kpl hpl_le
  have h5 : 200 ≤ 250 * X := by wr_omega
  have hr : (Kbfs + Kdep + Kupd + Kpl + 250) * X =
      Kbfs * X + Kdep * X + Kupd * X + Kpl * X + 250 * X := by ring
  wr_omega

set_option maxHeartbeats 600000 in
theorem dynShrinkPhase2a_meets {ws : ℕ} {prog : Program} {f bfsP depP updTopP placeAllP : ℕ}
    {Kbfs Kdep Kupd Kpl : ℕ}
    (hf : prog.procs[f]? = some (dynShrinkPhase2a bfsP depP updTopP placeAllP))
    (hbfs : Meets ws prog bfsP ((tdBfsOrdersSpec ws).withCost fun d _ => Kbfs * (d.ms + 1)))
    (hdep : Meets ws prog depP ((tdComputeDepthsSpec ws).withCost fun (_, ord, _, _) _ => Kdep * (ord.length + 1)))
    (hupd : Meets ws prog updTopP ((tdUpdateTopListSpec ws).withCost fun d _ => Kupd * (d.nodes.length * (d.B * d.B + 1) + 1)))
    (hpl : Meets ws prog placeAllP ((tdPlaceAllEdgesSpec ws).withCost fun d _ => Kpl * (d.G0.m * (d.B + 1) + 1))) :
    Meets ws prog f ((dynShrinkPhase2aSpec ws).withCost fun d _ =>
      (Kbfs + Kdep + Kupd + Kpl + 250) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) := by
  sep_enter d with hParams hmLive hroot hG_simp hG_adj hG_n hG_m hW ht hbl_len hbag_len
    hdep_len htop_len hlive_bags hpHdr_ws hpG2_ws hpTop_ws hws
  have hB_eq : d.h'.B = dynBagCap d.k := hParams.2.2.2.2.1
  have hcap_eq : d.h'.cap = dynCap d.M d.k d.s.n := hParams.2.2.2.2.2.2.1
  have hms_le : d.ms ≤ d.h'.cap := ht.ms_le
  have hpar_len : d.par'.length = d.h'.cap := ht.par_len
  have hlen36 : d.h'.toList.length = 36 := d.h'.toList_length
  obtain ⟨hcapBB_ws, hcapB_le, hB_ge19, hB_le_BB⟩ := phase2a_word_bounds hG_m hws
  rw [← hcap_eq] at hcapBB_ws hcapB_le
  rw [← hB_eq] at hcapBB_ws hcapB_le hB_ge19 hB_le_BB
  clear hParams hws
  -- Read header fields (keeping `d.h'.toList` folded):
  sep_step -- B := mem[pActiveHdr + 4]
  sep_step -- cap := mem[pActiveHdr + 6]
  sep_step -- ms := mem[pActiveHdr + 7]
  sep_step -- root := mem[pActiveHdr + 8]
  sep_step -- pPar := mem[pActiveHdr + 15]
  sep_step -- pLeft := mem[pActiveHdr + 16]
  sep_step -- pRight := mem[pActiveHdr + 17]
  sep_step -- pBagLen := mem[pActiveHdr + 18]
  sep_step -- pBag := mem[pActiveHdr + 19]
  sep_step -- pEdges := mem[pActiveHdr + 20]
  sep_step -- pDep := mem[pActiveHdr + 21]
  sep_step -- pTop := mem[pActiveHdr + 25]
  subst_vars
  simp only [dynHdr_get_4, dynHdr_get_6, dynHdr_get_7, dynHdr_get_8,
    dynHdr_get_15, dynHdr_get_16, dynHdr_get_17, dynHdr_get_18, dynHdr_get_19,
    dynHdr_get_20, dynHdr_get_21, dynHdr_get_25]
  sep_step -- pBotOrd := pTopOrd + cap
  subst_vars
  sep_words
  -- Call `bfsP`:
  rw [hmLive, hroot]
  sep_step from (BfsOrdersIn.mk d.ms d.h'.cap d.D_out d.par' d.left' d.right')
  wr_set topOrd := bfsQueueRun d.h'.cap d.left' d.right' d.D_out.tree.root.1 d.ms
  have hbfs_ok := bfsQueueRun_correct ht
  have htop_len_ms : topOrd.length = d.ms := hbfs_ok.2.2.1
  -- Call `depP`:
  have hdep_ord_ok : ∀ i (hi : i < topOrd.length), topOrd[i]'hi < d.h'.cap ∧
      d.par'.getD (topOrd[i]'hi) d.h'.cap ≤ d.h'.cap := by
    intro i hi
    have hx_ms : topOrd[i]'hi < d.ms := (hbfs_ok.1 d.ms le_rfl).2 _ (List.getElem_mem hi)
    refine ⟨lt_of_lt_of_le hx_ms hms_le, ?_⟩
    have hpar := ht.par_eq ⟨topOrd[i]'hi, hx_ms⟩
    cases hp' : d.D_out.tree.parent ⟨topOrd[i]'hi, hx_ms⟩ with
    | none => rw [hp'] at hpar; dsimp only at hpar; rw [hpar]
    | some p => rw [hp'] at hpar; dsimp only at hpar; rw [hpar]; exact le_of_lt (lt_of_lt_of_le p.isLt hms_le)
  have hdep_ws_ok : ∀ i (hi : i < topOrd.length),
      let dcur := computeDepthsModel d.h'.cap topOrd d.par' d.dep0 i
      let p := d.par'.getD (topOrd[i]'hi) d.h'.cap
      p < d.h'.cap → dcur.getD p 0 + 1 < 2 ^ ws := by
    intro i hi dcur p hp_lt
    have hx_ms : topOrd[i]'hi < d.ms := (hbfs_ok.1 d.ms le_rfl).2 _ (List.getElem_mem hi)
    have hpar := ht.par_eq ⟨topOrd[i]'hi, hx_ms⟩
    cases hp' : d.D_out.tree.parent ⟨topOrd[i]'hi, hx_ms⟩ with
    | none => rw [hp'] at hpar; dsimp only at hpar; dsimp only [p] at hp_lt; wr_omega
    | some pv =>
      rw [hp'] at hpar; dsimp only at hpar
      have hp_eq : p = pv.1 := hpar
      obtain ⟨j, hj_lt, hj_eq⟩ := hbfs_ok.2.2.2.2.2 i hi hx_ms pv hp'
      have hdm := computeDepthsModel_of_bfs ht hdep_len
      have hj_eq' : topOrd.getD j 0 = pv.1 := hj_eq
      have hcur_eq : dcur.getD pv.1 0 = d.D_out.tree.depth pv := by
        have hstep := hdm i (le_of_lt (htop_len_ms ▸ hi)) j hj_lt (by rw [hj_eq']; exact pv.isLt)
        rw [show (⟨topOrd.getD j 0, by rw [hj_eq']; exact pv.isLt⟩ : Fin d.ms) = pv from Fin.ext hj_eq'] at hstep
        rw [hj_eq'] at hstep
        exact hstep
      have hdep_le : d.D_out.tree.depth pv ≤ d.ms := by
        have h1 : d.D_out.tree.depth pv < d.D_out.tree.height d.D_out.tree.root := by
          have := Finset.le_sup (f := fun u => d.D_out.tree.depth u - d.D_out.tree.depth d.D_out.tree.root + 1)
            (d.D_out.tree.mem_subtree_iff.mpr (d.D_out.tree.root_ancestor pv))
          simp only [d.D_out.tree.depth_root, Nat.sub_zero] at this
          unfold RootedTree.height; simp only [d.D_out.tree.depth_root, Nat.sub_zero]
          exact Nat.lt_of_succ_le this
        have h2 : d.D_out.tree.height d.D_out.tree.root ≤ d.D_out.tree.size d.D_out.tree.root :=
          d.D_out.tree.height_le_size _
        have h3 : d.D_out.tree.size d.D_out.tree.root ≤ d.ms := by
          unfold RootedTree.size; simpa using Finset.card_le_univ (d.D_out.tree.subtree d.D_out.tree.root)
        wr_omega
      rw [hp_eq, hcur_eq]; wr_omega
  sep_step from (d.h'.cap, topOrd, d.par', d.dep0)
  wr_set dep' := computeDepthsModel d.h'.cap topOrd d.par' d.dep0 topOrd.length
  have hdep'_len : dep'.length = d.h'.cap := by rw [computeDepthsModel_length, hdep_len]
  have hdep'_eq : ∀ v : Fin d.ms, dep'.getD v.1 0 = d.D_out.tree.depth v := by
    intro v
    have hmem : v.1 ∈ topOrd := hbfs_ok.2.2.2.2.1 v
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    have hj_d : topOrd.getD j 0 = v.1 := by rw [List.getD_eq_getElem _ _ hj_lt]; exact hj_eq
    have hstep := computeDepthsModel_of_bfs ht hdep_len d.ms le_rfl j (htop_len_ms ▸ hj_lt)
      (by rw [hj_d]; exact v.isLt)
    dsimp only [dep']
    rw [htop_len_ms]
    rw [show (⟨topOrd.getD j 0, by rw [hj_d]; exact v.isLt⟩ : Fin d.ms) = v from Fin.ext hj_d] at hstep
    rw [hj_d] at hstep
    exact hstep
  -- Call `updTopP`:
  wr_set bagOf : ℕ → Finset ℕ := fun x => if hx : x < d.ms then d.D_out.bag ⟨x, hx⟩ else ∅
  have hupd_nodes : ∀ i (hi : i < topOrd.length),
      let x := topOrd[i]'hi
      let p := d.par'.getD x d.h'.cap
      x < d.h'.cap ∧ p ≤ d.h'.cap ∧
      d.bl'.getD x 0 = (bagOf x).card ∧ (bagOf x).card ≤ d.h'.B ∧
      flatRow d.bag' d.h'.B x = encodeBagRow d.h'.B (bagOf x) ∧
      (∀ u ∈ bagOf x, u < d.s.n) ∧
      (p < d.h'.cap → p ≠ x ∧
        d.bl'.getD p 0 = (bagOf p).card ∧ (bagOf p).card ≤ d.h'.B ∧
        flatRow d.bag' d.h'.B p = encodeBagRow d.h'.B (bagOf p)) := by
    intro i hi x p
    have hx_ms : x < d.ms := (hbfs_ok.1 d.ms le_rfl).2 x (List.getElem_mem hi)
    wr_set xv : Fin d.ms := ⟨x, hx_ms⟩
    have hbx : bagOf x = d.D_out.bag xv := by simp [bagOf, hx_ms, xv]
    have hcard_x : (d.D_out.bag xv).card ≤ d.h'.B := by
      have := hW xv; rw [hB_eq]; unfold dynBagCap dynEllAut; wr_omega
    refine ⟨lt_of_lt_of_le hx_ms hms_le, (hdep_ord_ok i hi).2,
      by rw [hbx]; exact (hlive_bags xv).1, by rw [hbx]; exact hcard_x,
      by rw [hbx]; exact (hlive_bags xv).2,
      fun u hu => Finset.mem_range.mp (d.hD_out.1 xv (hbx ▸ hu)), fun hp_lt => ?_⟩
    have hpar := ht.par_eq xv
    cases hp' : d.D_out.tree.parent xv with
    | none => rw [hp'] at hpar; dsimp only [xv] at hpar; dsimp only [p] at hp_lt; wr_omega
    | some pv =>
      rw [hp'] at hpar; dsimp only [xv] at hpar
      have hp_eq : p = pv.1 := hpar
      have hp_ne : p ≠ x := fun h => by
        have : pv = xv := Fin.ext (hp_eq.symm.trans h)
        have hd := d.D_out.tree.depth_eq_succ_of_parent hp'
        rw [this] at hd; wr_omega
      have hbp : bagOf p = d.D_out.bag pv := by simp [bagOf, hp_eq, pv.isLt]
      have hcard_p : (d.D_out.bag pv).card ≤ d.h'.B := by
        have := hW pv; rw [hB_eq]; unfold dynBagCap dynEllAut; wr_omega
      rw [hbp, hp_eq]
      exact ⟨by rw [← hp_eq]; exact hp_ne, (hlive_bags pv).1, hcard_p, (hlive_bags pv).2⟩
  sep_step from (TdUpdateTopListIn.mk d.h'.cap d.s.n d.h'.B topOrd d.par' d.bl' d.bag' d.top0 bagOf)
  wr_set top' := updateTopListModel d.h'.cap topOrd d.par' bagOf d.top0 topOrd.length
  have htop'_len : top'.length = d.s.n := by rw [updateTopListModel_length, htop_len]
  have htop'_eq_any : ∀ u (hu : u < d.s.n) (defv : ℕ),
      top'.getD u defv = (d.D_out.topNode d.hD_out (Finset.mem_range.mpr hu)).1 := by
    intro u hu defv
    have h0 := updateTopListModel_of_bfs d.hD_out ht htop_len u hu
    dsimp only [top']
    rw [htop_len_ms]
    rw [List.getD_eq_getElem _ _ (by rw [updateTopListModel_length, htop_len]; exact hu)] at h0 ⊢
    exact h0
  -- Reclaim `pTopOrd` back into `Assn.block pTopOrd d.h'.cap`:
  sep_apply (show Assn.list pTopOrd topOrd * Assn.block (pTopOrd + d.ms) (d.h'.cap - d.ms) ≤
      Assn.block pTopOrd d.h'.cap by
    refine le_trans (mul_le_mul' (list_le_block_lb pTopOrd topOrd) le_rfl) ?_
    rw [htop_len_ms, ← Assn.block_add]; exact le_of_eq (congrArg (Assn.block pTopOrd) (by wr_omega)))
  -- Call `placeAllP`:
  have hD_G0 : d.D_out.IsRootedTD d.G0.adj (Finset.range d.s.n) := hG_adj.symm ▸ d.hD_out
  have htop_eq_G : ∀ {G1 G2 : SimpleGraph ℕ} (_hG : G1 = G2)
      (h1 : d.D_out.IsRootedTD G1 (Finset.range d.s.n))
      (h2 : d.D_out.IsRootedTD G2 (Finset.range d.s.n)) (u : ℕ) (hu : u ∈ Finset.range d.s.n),
      d.D_out.topNode h1 hu = d.D_out.topNode h2 hu := by
    rintro G1 _ rfl h1 h2 u hu; rfl
  have htop'_0 : ∀ u (hu : u < d.s.n),
      top'.getD u 0 = (d.D_out.topNode hD_G0 (Finset.mem_range.mpr hu)).1 := by
    intro u hu
    rw [htop'_eq_any u hu 0, htop_eq_G hG_adj hD_G0 d.hD_out u (Finset.mem_range.mpr hu)]
  have hnodes_pl : ∀ x : Fin d.ms, dep'.getD x.1 0 = d.D_out.tree.depth x ∧
      d.bl'.getD x.1 0 = (d.D_out.bag x).card ∧ (d.D_out.bag x).card ≤ d.h'.B ∧
      flatRow d.bag' d.h'.B x.1 = encodeBagRow d.h'.B (d.D_out.bag x) := fun x =>
    ⟨hdep'_eq x, (hlive_bags x).1, by have := hW x; rw [hB_eq]; unfold dynBagCap dynEllAut; wr_omega,
      (hlive_bags x).2⟩
  sep_step from (PlaceAllEdgesIn.mk d.h'.cap d.ms d.s.n d.h'.B d.G0 d.D_out hD_G0 top' dep' d.bl' d.bag')
  -- Identify `annotatedOfRootedTD d.D_out hD_G0` with `annotatedOfRootedTD d.D_out d.hD_out`:
  have hAT_eq : annotatedOfRootedTD d.D_out hD_G0 = annotatedOfRootedTD d.D_out d.hD_out := by
    unfold annotatedOfRootedTD; congr 1; funext x; ext e
    simp only [Finset.mem_filter, Finset.mem_image, hG_adj]
  have hedg_at : ∀ v : Fin d.ms, flatRow edges' (d.h'.B * d.h'.B) v.1 =
      encodeClAdj d.h'.B (bagFinGraph ((annotatedOfRootedTD d.D_out d.hD_out).bag v)
        ((annotatedOfRootedTD d.D_out d.hD_out).edges v)) := by
    intro v; rw [← hAT_eq]
    exact (by assumption : ∀ x : Fin d.ms, flatRow edges' (d.h'.B * d.h'.B) x.1 =
      encodeClAdj d.h'.B (bagFinGraph (d.D_out.bag x) ((annotatedOfRootedTD d.D_out hD_G0).edges x))) v
  have htop'_cap : ∀ u (hu : u < d.s.n),
      top'.getD u d.h'.cap = (d.D_out.topNode d.hD_out (Finset.mem_range.mpr hu)).1 :=
    fun u hu => htop'_eq_any u hu d.h'.cap
  have hcr_tot : Kbfs * (d.ms + 1) + Kdep * (topOrd.length + 1) +
      Kupd * (topOrd.length * (d.h'.B * d.h'.B + 1) + 1) +
      Kpl * (d.G0.m * (d.h'.B + 1) + 1) + 200 ≤
      (Kbfs + Kdep + Kupd + Kpl + 250) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ) := by
    rw [htop_len_ms]
    exact phase2a_credit_bound (numColors := d.numColors) (φ := d.φ) hcap_eq hB_eq hms_le hG_m
  sep_step -- return 0

/-! ## Section 2: Phase 2b (`dynShrinkPhase2b`) -/

/-- Phase 2b of `dynShrink`: runs bottom-up closure-automaton rebuild (`tdRebuildBottomUp`) and
witness-automaton rebuild (`witTdRebuildBottomUp`) along `botOrd`. -/
wram_def dynShrinkPhase2b (clRebP witRebP : ℕ) (pActiveHdr, pBotOrd, pAutScr) {
  ell := mem[pActiveHdr + 3]
  cap := mem[pActiveHdr + 6]
  ms := mem[pActiveHdr + 7]
  Scl := mem[pActiveHdr + 12]
  Swit := mem[pActiveHdr + 13]
  pPar := mem[pActiveHdr + 15]
  pLeft := mem[pActiveHdr + 16]
  pRight := mem[pActiveHdr + 17]
  pBagLen := mem[pActiveHdr + 18]
  pBag := mem[pActiveHdr + 19]
  pEdges := mem[pActiveHdr + 20]
  pHeight := mem[pActiveHdr + 22]
  pSize := mem[pActiveHdr + 23]
  pCmp := mem[pActiveHdr + 24]
  pClState := mem[pActiveHdr + 26]
  pWitState := mem[pActiveHdr + 27]
  pClCtx := mem[pActiveHdr + 28]
  pWitCtx := mem[pActiveHdr + 29]
  _r1 := clRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
    pBotOrd, ms, cap, ell, Scl, pClCtx, pAutScr)
  _r2 := witRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pWitState,
    pBotOrd, ms, cap, ell, Swit, pWitCtx, pAutScr)
  return 0
}

structure ShrinkPhase2bIn where
  numColors : ℕ
  ms : ℕ
  M : ℕ
  k : ℕ
  φ : MSO2Formula numColors
  h' : DynHdr
  s : ColoredGraph numColors
  AT : AnnotatedTD (Fin ms)
  hAT : AT.IsAnnotatedTD s.adj (Finset.range s.n)
  par' : List ℕ
  left' : List ℕ
  right' : List ℕ
  bl' : List ℕ
  bag' : List ℕ
  edges' : List ℕ
  h0 : List ℕ
  s0 : List ℕ
  c0 : List ℕ
  cl0 : List ℕ
  wit0 : List ℕ

def dynShrinkPhase2bSpec (ws : ℕ) : Spec ShrinkPhase2bIn where
  pre := fun d args =>
    ⨆ (pActiveHdr : ℕ) (pBotOrd : ℕ) (pAutScr : ℕ),
      let ell := dynEllAut d.k
      let B := dynBagCap d.k
      let cCl := leanSmallClosureC d.k
      let A := witnessDTA ell d.numColors d.φ
      let botOrd := (bfsQueueRun d.h'.cap d.left' d.right' d.AT.tree.root.1 d.ms).reverse
      let autScr := 3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell)
      ⌜args = [pActiveHdr, pBotOrd, pAutScr] ∧
        d.h'.ParamsMatch d.M d.k d.numColors A.numStates d.s.n ∧
        d.h'.mLive = d.ms ∧
        d.AT.tree.IsBinary ∧ d.AT.toRootedTD.WidthAtMost (leanDynWidth d.k) ∧
        FlatBinTree d.ms d.h'.cap d.AT.toRootedTD d.par' d.left' d.right' ∧
        d.bl'.length = d.h'.cap ∧ d.bag'.length = d.h'.cap * B ∧
        d.edges'.length = d.h'.cap * (B * B) ∧
        d.h0.length = d.h'.cap ∧ d.s0.length = d.h'.cap ∧ d.c0.length = d.h'.cap ∧
        d.cl0.length = d.h'.cap * dynScl d.k ∧ d.wit0.length = d.h'.cap * dynSwit d.k A.numStates ∧
        (∀ v : Fin d.ms, d.bl'.getD v.1 0 = (d.AT.bag v).card ∧
          flatRow d.bag' B v.1 = encodeBagRow B (d.AT.bag v) ∧
          flatRow d.edges' (B * B) v.1 = encodeClAdj B (bagFinGraph (d.AT.bag v) (d.AT.edges v))) ∧
        pActiveHdr + 36 < 2 ^ ws ∧
        dynShrinkWordBound d.M d.k d.numColors d.φ d.s.n < 2 ^ ws⌝ *
      Assn.list pActiveHdr d.h'.toList *
      Assn.list d.h'.pPar d.par' * Assn.list d.h'.pLeft d.left' * Assn.list d.h'.pRight d.right' *
      Assn.list d.h'.pBagLen d.bl' * Assn.list d.h'.pBag d.bag' * Assn.list d.h'.pEdges d.edges' *
      Assn.list d.h'.pHeight d.h0 * Assn.list d.h'.pSize d.s0 * Assn.list d.h'.pCmp d.c0 *
      Assn.list d.h'.pClState d.cl0 * Assn.list d.h'.pWitState d.wit0 *
      Assn.list d.h'.pClCtx [cCl, ell] *
      Assn.list d.h'.pWitCtx (witCtxList ell d.s.n d.numColors d.s.colorMask A) *
      Assn.list pBotOrd botOrd *
      Assn.block pAutScr autScr
  post := fun d args o =>
    ⨆ (pActiveHdr : ℕ) (pBotOrd : ℕ) (pAutScr : ℕ)
      (h' : List ℕ) (s' : List ℕ) (c' : List ℕ) (cl' : List ℕ) (wit' : List ℕ),
      let ell := dynEllAut d.k
      let B := dynBagCap d.k
      let cCl := leanSmallClosureC d.k
      let A := witnessDTA ell d.numColors d.φ
      let botOrd := (bfsQueueRun d.h'.cap d.left' d.right' d.AT.tree.root.1 d.ms).reverse
      let autScr := 3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell)
      let BG : BoundariedGraph :=
        ⟨d.s.adj, Finset.range d.s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
      ⌜args = [pActiveHdr, pBotOrd, pAutScr] ∧ o = 0 ∧
        h'.length = d.h'.cap ∧ s'.length = d.h'.cap ∧ c'.length = d.h'.cap ∧
        cl'.length = d.h'.cap * dynScl d.k ∧ wit'.length = d.h'.cap * dynSwit d.k A.numStates ∧
        (∀ v : Fin d.ms,
          h'.getD v.1 0 = d.AT.tree.height v ∧
          s'.getD v.1 0 = d.AT.tree.size v ∧
          c'.getD v.1 0 = (d.AT.component v).card) ∧
        (∃ hbin : d.AT.tree.IsBinary,
          (∀ v : Fin d.ms,
            clStateRowRep cCl ell (d.AT.adhesion v)
              ((closureAutomaton cCl ell).run (closureAutomaton_isSymmetric _ _)
                (BoundariedTD.ofAnnotatedTD d.AT) (BG := BG) ⟨d.hAT, Finset.empty_subset _, rfl⟩ hbin v)
              (flatRow cl' (dynScl d.k) v.1)) ∧
          (∀ v : Fin d.ms,
            witStateRep ell d.s.n A.numStates (d.AT.adhesion v)
              ((hornerWitnessAutomaton ell d.numColors d.s.colorMask d.φ).run
                (hornerWitnessAutomaton_isSymmetric _ _ _ _)
                (BoundariedTD.ofAnnotatedTD d.AT) (BG := BG) ⟨d.hAT, Finset.empty_subset _, rfl⟩ hbin v)
              (flatRow wit' (dynSwit d.k A.numStates) v.1)))⌝ *
      Assn.list pActiveHdr d.h'.toList *
      Assn.list d.h'.pPar d.par' * Assn.list d.h'.pLeft d.left' * Assn.list d.h'.pRight d.right' *
      Assn.list d.h'.pBagLen d.bl' * Assn.list d.h'.pBag d.bag' * Assn.list d.h'.pEdges d.edges' *
      Assn.list d.h'.pHeight h' * Assn.list d.h'.pSize s' * Assn.list d.h'.pCmp c' *
      Assn.list d.h'.pClState cl' * Assn.list d.h'.pWitState wit' *
      Assn.list d.h'.pClCtx [cCl, ell] *
      Assn.list d.h'.pWitCtx (witCtxList ell d.s.n d.numColors d.s.colorMask A) *
      Assn.list pBotOrd botOrd *
      Assn.block pAutScr autScr

private lemma phase2b_word_bounds {ws M k numColors n cap ms : ℕ} {φ : MSO2Formula numColors}
    (hcap : cap = dynCap M k n) (hms : ms ≤ cap)
    (hwb : dynShrinkWordBound M k numColors φ n < 2 ^ ws) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    let Q := (witnessDTA ell numColors φ).numStates
    let autScr := 3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell)
    3 * (ell + 1) + clAutWrapScrWords cCl ell ≤ autScr ∧
    3 * (ell + 1) + witEvalScrWords ell ≤ autScr ∧
    cap + cap * ((ell + 1) * (ell + 1)) + cap * dynScl k +
      3 * (ell + 1) + clAutWrapScrWords cCl ell + 2 * ms + 2 * n + 2 * cCl * (ms + 1) + 64 < 2 ^ ws ∧
    cap + cap * ((ell + 1) * (ell + 1)) + cap * dynSwit k Q +
      3 * (ell + 1) + witEvalScrWords ell +
      treeAlphabetSize ell (2 ^ numColors) 1 * 2 * Q * Q + 2 * ms + 2 * n + 64 < 2 ^ ws := by
  dsimp only
  subst hcap
  have h1 : 3 * (dynEllAut k + 1) + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) ≤
      3 * dynBagCap k + max (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)) (witEvalScrWords (dynEllAut k)) :=
    Nat.add_le_add_left (le_max_left _ _) _
  have h2 : 3 * (dynEllAut k + 1) + witEvalScrWords (dynEllAut k) ≤
      3 * dynBagCap k + max (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)) (witEvalScrWords (dynEllAut k)) :=
    Nat.add_le_add_left (le_max_right _ _) _
  have hscr : 3 * dynBagCap k + max (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k))
      (witEvalScrWords (dynEllAut k)) ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords; dsimp only; wr_omega
  have hms_c : 2 * leanSmallClosureC k * (ms + 1) ≤ 2 * leanSmallClosureC k * (dynCap M k n + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hB : dynBagCap k = dynEllAut k + 1 := rfl
  unfold dynShrinkWordBound at hwb
  dsimp only at hwb
  rw [hB] at hwb
  exact ⟨h1, h2, by wr_omega, by wr_omega⟩

private lemma phase2b_credit_bound {M k numColors n cap ms Kcl Kwit : ℕ}
    {φ : MSO2Formula numColors}
    (hcap : cap = dynCap M k n) (hms : ms ≤ cap) :
    let ell := dynEllAut k
    let cCl := leanSmallClosureC k
    let Q := (witnessDTA ell numColors φ).numStates
    Kcl * (ms * (clEvalCost cCl ell + ell + 2) + 1) +
      Kwit * (ms * (witEvalCost ell Q + ell + 2) + 1) + 200 ≤
    (Kcl + Kwit + 250) * ((n + 1) * dynShrinkCostConst M k numColors φ) := by
  dsimp only
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set cCl := leanSmallClosureC k
  wr_set Q := (witnessDTA ell numColors φ).numStates
  wr_set CC := dynShrinkCostConst M k numColors φ
  wr_set X := (n + 1) * CC
  have hcap_lin : cap ≤ dynCapFactor M k * (n + 1) := hcap ▸ dynCap_le_factor_mul M k n
  have hcost_cl : ms * (clEvalCost cCl ell + ell + 2) + 1 ≤ X := by
    unfold X CC dynShrinkCostConst; dsimp only
    have h1 := Nat.mul_le_mul_right (clEvalCost cCl ell + ell + 2) (le_trans hms hcap_lin)
    have h2 : dynCapFactor M k * (n + 1) * (clEvalCost cCl ell + ell + 2) =
        (n + 1) * (dynCapFactor M k * (clEvalCost cCl ell + ell + 2)) := by ring
    have h3 : dynCapFactor M k * (clEvalCost cCl ell + ell + 2) + 1 ≤
        dynCapFactor M k * (B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16) +
        M * (26 * B + 64) + 128 := by
      have : clEvalCost cCl ell + ell + 2 ≤ B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16 := by wr_omega
      have := Nat.mul_le_mul_left (dynCapFactor M k) this
      wr_omega
    have h4 := Nat.mul_le_mul_left (n + 1) h3
    have h5 : (n + 1) * (dynCapFactor M k * (clEvalCost cCl ell + ell + 2) + 1) =
        (n + 1) * (dynCapFactor M k * (clEvalCost cCl ell + ell + 2)) + (n + 1) := by ring
    dsimp only [B, cCl, ell, Q] at h1 h2 h3 h4 h5 ⊢
    wr_omega
  have hcost_wit : ms * (witEvalCost ell Q + ell + 2) + 1 ≤ X := by
    unfold X CC dynShrinkCostConst; dsimp only
    have h1 := Nat.mul_le_mul_right (witEvalCost ell Q + ell + 2) (le_trans hms hcap_lin)
    have h2 : dynCapFactor M k * (n + 1) * (witEvalCost ell Q + ell + 2) =
        (n + 1) * (dynCapFactor M k * (witEvalCost ell Q + ell + 2)) := by ring
    have h3 : dynCapFactor M k * (witEvalCost ell Q + ell + 2) + 1 ≤
        dynCapFactor M k * (B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16) +
        M * (26 * B + 64) + 128 := by
      have : witEvalCost ell Q + ell + 2 ≤ B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16 := by wr_omega
      have := Nat.mul_le_mul_left (dynCapFactor M k) this
      wr_omega
    have h4 := Nat.mul_le_mul_left (n + 1) h3
    have h5 : (n + 1) * (dynCapFactor M k * (witEvalCost ell Q + ell + 2) + 1) =
        (n + 1) * (dynCapFactor M k * (witEvalCost ell Q + ell + 2)) + (n + 1) := by ring
    dsimp only [B, cCl, ell, Q] at h1 h2 h3 h4 h5 ⊢
    wr_omega
  have hX1 : 1 ≤ X := by
    have hCC1 : 1 ≤ CC := by unfold CC dynShrinkCostConst; dsimp only; wr_omega
    exact Nat.mul_pos (Nat.succ_pos n) hCC1
  have h1 := Nat.mul_le_mul_left Kcl hcost_cl
  have h2 := Nat.mul_le_mul_left Kwit hcost_wit
  have h3 : 200 ≤ 250 * X := by wr_omega
  have hr : (Kcl + Kwit + 250) * X = Kcl * X + Kwit * X + 250 * X := by ring
  wr_omega

set_option maxHeartbeats 600000 in
theorem dynShrinkPhase2b_meets {ws : ℕ} {prog : Program} {f clRebP witRebP : ℕ}
    {Kcl Kwit : ℕ}
    (hf : prog.procs[f]? = some (dynShrinkPhase2b clRebP witRebP))
    (hcl : ∀ c, Meets ws prog clRebP
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
          (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost
        fun d _ => Kcl * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1)))
    (hwit : ∀ ℓ₀ numColors n vcol A, Meets ws prog witRebP
      ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
          (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
          (witExtraPre ℓ₀ n numColors A ws)).withCost
        fun d _ => Kwit * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1))) :
    Meets ws prog f ((dynShrinkPhase2bSpec ws).withCost fun d _ =>
      (Kcl + Kwit + 250) * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) := by
  sep_enter d with hParams hmLive hbin hW ht hbl_len hbag_len hedg_len hh0 hs0 hc0 hcl0 hwit0 hnodes hpHdr_ws hws
  have hcl_calls := hcl (leanSmallClosureC d.k)
  have hwit_calls := hwit (dynEllAut d.k) d.numColors d.s.n d.s.colorMask
    (witnessDTA (dynEllAut d.k) d.numColors d.φ)
  clear hcl hwit
  have hell_eq : d.h'.ell_aut = dynEllAut d.k := hParams.2.2.2.1
  have hcap_eq : d.h'.cap = dynCap d.M d.k d.s.n := hParams.2.2.2.2.2.2.1
  have hScl_eq : d.h'.Scl = dynScl d.k := hParams.2.2.2.2.2.2.2.2.2.2.1
  have hSwit_eq : d.h'.Swit = dynSwit d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates :=
    hParams.2.2.2.2.2.2.2.2.2.2.2.1
  have hms_le : d.ms ≤ d.h'.cap := ht.ms_le
  have hlen36 : d.h'.toList.length = 36 := d.h'.toList_length
  have hwb_2b := phase2b_word_bounds hcap_eq hms_le hws
  clear hParams hws
  -- Hide exponential/large closure & witness size terms from `sep_step` / `omega` `whnf`:
  rw [← hScl_eq] at hcl0
  rw [← hSwit_eq] at hwit0
  generalize hwc : witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
    (witnessDTA (dynEllAut d.k) d.numColors d.φ) = witCtxL
  generalize hclScr : clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k) = clScrW
  generalize hAutScrW : 3 * dynBagCap d.k + max clScrW (witEvalScrWords (dynEllAut d.k)) = autScrW
  generalize hCCW : dynShrinkCostConst d.M d.k d.numColors d.φ = ccW
  -- Read header fields (keeping `d.h'.toList` folded; no `set` bindings before `sep_step`):
  sep_step -- ell := mem[pActiveHdr + 3]
  sep_step -- cap := mem[pActiveHdr + 6]
  sep_step -- ms := mem[pActiveHdr + 7]
  sep_step -- Scl := mem[pActiveHdr + 12]
  sep_step -- Swit := mem[pActiveHdr + 13]
  sep_step -- pPar := mem[pActiveHdr + 15]
  sep_step -- pLeft := mem[pActiveHdr + 16]
  sep_step -- pRight := mem[pActiveHdr + 17]
  sep_step -- pBagLen := mem[pActiveHdr + 18]
  sep_step -- pBag := mem[pActiveHdr + 19]
  sep_step -- pEdges := mem[pActiveHdr + 20]
  sep_step -- pHeight := mem[pActiveHdr + 22]
  sep_step -- pSize := mem[pActiveHdr + 23]
  sep_step -- pCmp := mem[pActiveHdr + 24]
  sep_step -- pClState := mem[pActiveHdr + 26]
  sep_step -- pWitState := mem[pActiveHdr + 27]
  sep_step -- pClCtx := mem[pActiveHdr + 28]
  sep_step -- pWitCtx := mem[pActiveHdr + 29]
  subst ell cap ms Scl Swit pPar pLeft pRight pBagLen pBag pEdges pHeight pSize pCmp
    pClState pWitState pClCtx pWitCtx
  simp only [dynHdr_get_3, dynHdr_get_6, dynHdr_get_7, dynHdr_get_12, dynHdr_get_13,
    dynHdr_get_15, dynHdr_get_16, dynHdr_get_17, dynHdr_get_18, dynHdr_get_19,
    dynHdr_get_20, dynHdr_get_22, dynHdr_get_23, dynHdr_get_24, dynHdr_get_26,
    dynHdr_get_27, dynHdr_get_28, dynHdr_get_29]
  rw [hell_eq, hmLive]
  sep_words
  wr_set ell0 := dynEllAut d.k
  wr_set cCl0 := leanSmallClosureC d.k
  wr_set A0 := witnessDTA ell0 d.numColors d.φ
  wr_set Q0 := A0.numStates
  wr_set botOrd0 := (bfsQueueRun d.h'.cap d.left' d.right' d.AT.tree.root.1 d.ms).reverse
  have hrev := bfsReverse_bottomUp ht
  have hblen_ms : botOrd0.length = d.ms := hrev.1
  -- Split `pAutScr` for closure rebuild:
  have hscr_cl_le : 3 * (ell0 + 1) + clScrW ≤ autScrW := by
    rw [← hAutScrW, ← hclScr]; exact hwb_2b.1
  have hscr_wit_le : 3 * (ell0 + 1) + witEvalScrWords ell0 ≤ autScrW := by
    rw [← hAutScrW, ← hclScr]; exact hwb_2b.2.1
  sep_apply (show Assn.block pAutScr autScrW =
      Assn.block pAutScr (3 * (ell0 + 1) + clScrW) *
      Assn.block (pAutScr + (3 * (ell0 + 1) + clScrW)) (autScrW - (3 * (ell0 + 1) + clScrW)) by
    rw [← Assn.block_add]; exact congrArg (Assn.block pAutScr) (by wr_omega))
  wr_set BG : BoundariedGraph :=
    ⟨d.s.adj, Finset.range d.s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  wr_set ρCl := (closureAutomaton cCl0 ell0).run (closureAutomaton_isSymmetric cCl0 ell0)
    (BoundariedTD.ofAnnotatedTD d.AT) (BG := BG) ⟨d.hAT, Finset.empty_subset _, rfl⟩ hbin
  wr_set dCl : TdRebuildIn ClosureState :=
    ⟨d.h'.cap, ell0, d.h'.Scl, clScrW, botOrd0, d.par', d.left', d.right',
     d.bl', d.bag', d.edges', ⟨d.h0, d.s0, d.c0, d.cl0⟩,
     (fun u => if hu : u < d.ms then bagFinGraph (d.AT.bag ⟨u, hu⟩) (d.AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩),
     (fun u => if hu : u < d.ms then ρCl ⟨u, hu⟩ else ∅), [cCl0, ell0]⟩
  have hcl_pre : TdRebuildPre ws (fun ell => closureAutomaton cCl0 ell)
      (clStateRowRep cCl0) (clAutCtxOk cCl0) (clAutExtraPre cCl0 ws) dCl := by
    dsimp only [dCl]; rw [hScl_eq, ← hclScr]
    exact shrink_clRebuildPre (ws := ws) d.hAT hbin hW ht hbl_len hbag_len hedg_len
      hh0 hs0 hc0 (hScl_eq ▸ hcl0) (fun v => (hnodes v).1) (fun v => (hnodes v).2.1) (fun v => (hnodes v).2.2)
      hwb_2b.2.2.1
  have hms_dCl : d.ms = dCl.order.length := hblen_ms.symm
  sep_step from dCl
  rw [show dCl.order = botOrd0 from rfl, show dCl.ell = ell0 from rfl]
  generalize hClEvW : clEvalCost (leanSmallClosureC d.k) ell0 = clEvW
  have hcl_inv : TdRebuildInv (fun ell => closureAutomaton cCl0 ell) (clStateRowRep cCl0)
      d.h'.cap ell0 d.h'.Scl d.par' d.left' d.right' dCl.hbOf dCl.qOf dCl.dyn0 botOrd0 d.ms
      ⟨hL', sL', cL', stF'⟩ := by
    rwa [← hblen_ms]
  have hcl_stats := tdRebuildInv_full_stats d.hAT ht hcl_inv
  have hcl_eq : ∀ v : Fin d.ms, clStateRowRep cCl0 ell0 (d.AT.adhesion v) (ρCl v)
      (flatRow stF' d.h'.Scl v.1) := fun v => by
    have := (hcl_stats v).2.2.2; dsimp only [dCl] at this; simp only [v.isLt, ↓reduceDIte] at this; exact this
  have hdyn_lens : hL'.length = d.h'.cap ∧ sL'.length = d.h'.cap ∧
      cL'.length = d.h'.cap ∧ stF'.length = d.h'.cap * d.h'.Scl :=
    ⟨hcl_inv.2.1, hcl_inv.2.2.1, hcl_inv.2.2.2.1, hcl_inv.2.2.2.2.1⟩
  -- Rejoin `pAutScr` and re-split for witness rebuild:
  sep_apply (show Assn.block pAutScr (3 * (ell0 + 1) + clScrW) *
      Assn.block (pAutScr + (3 * (ell0 + 1) + clScrW)) (autScrW - (3 * (ell0 + 1) + clScrW)) =
      Assn.block pAutScr (3 * (ell0 + 1) + witEvalScrWords ell0) *
      Assn.block (pAutScr + (3 * (ell0 + 1) + witEvalScrWords ell0))
        (autScrW - (3 * (ell0 + 1) + witEvalScrWords ell0)) by
    rw [← Assn.block_add, ← Assn.block_add]; exact congrArg (Assn.block pAutScr) (by wr_omega))
  wr_set defQ : WitnessStateOf ell0 Q0 := ⟨fun _ => A0.init, fun _ _ => none⟩
  wr_set ρWit := (witAutFamily ell0 d.numColors d.s.colorMask A0 ell0).run
    (hornerWitnessAutomatonOf_isSymmetric ell0 d.numColors d.s.colorMask A0)
    (BoundariedTD.ofAnnotatedTD d.AT) (BG := BG) ⟨d.hAT, Finset.empty_subset _, rfl⟩ hbin
  wr_set dWit : TdRebuildIn (WitnessStateOf ell0 Q0) :=
    ⟨d.h'.cap, ell0, d.h'.Swit, witEvalScrWords ell0, botOrd0, d.par', d.left', d.right',
     d.bl', d.bag', d.edges', ⟨hL', sL', cL', d.wit0⟩,
     (fun u => if hu : u < d.ms then bagFinGraph (d.AT.bag ⟨u, hu⟩) (d.AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩),
     (fun u => if hu : u < d.ms then ρWit ⟨u, hu⟩ else defQ),
     witCtxL⟩
  have hwit_pre : TdRebuildPre ws (witAutFamily ell0 d.numColors d.s.colorMask A0)
      (witStateRepFamily ell0 d.s.n Q0) (witCtxOk ell0 d.s.n d.numColors d.s.colorMask A0)
      (witExtraPre ell0 d.s.n d.numColors A0 ws) dWit := by
    dsimp only [dWit]; rw [hSwit_eq, ← hwc]
    exact shrink_witRebuildPre (ws := ws) (φ := d.φ) d.hAT hbin hW ht hbl_len hbag_len hedg_len
      hdyn_lens.1 hdyn_lens.2.1 hdyn_lens.2.2.1 (hSwit_eq ▸ hwit0)
      (fun v => (hnodes v).1) (fun v => (hnodes v).2.1) (fun v => (hnodes v).2.2)
      hwb_2b.2.2.2
  have hms_dWit : d.ms = dWit.order.length := hblen_ms.symm
  sep_step from dWit
  rw [show dWit.order = botOrd0 from rfl, show dWit.ell = ell0 from rfl]
  generalize hWitEvW : witEvalCost (dynEllAut d.k) (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates = witEvW
  have hwit_inv : TdRebuildInv (witAutFamily ell0 d.numColors d.s.colorMask A0)
      (witStateRepFamily ell0 d.s.n Q0)
      d.h'.cap ell0 d.h'.Swit d.par' d.left' d.right' dWit.hbOf dWit.qOf dWit.dyn0 botOrd0 d.ms
      ⟨hL'_1, sL'_1, cL'_1, stF'_1⟩ := by
    rwa [← hblen_ms]
  have hwit_stats := tdRebuildInv_full_stats d.hAT ht hwit_inv
  have hwit_eq : ∀ v : Fin d.ms, witStateRep ell0 d.s.n Q0 (d.AT.adhesion v) (ρWit v)
      (flatRow stF'_1 d.h'.Swit v.1) := fun v => by
    have := (hwit_stats v).2.2.2; dsimp only [dWit] at this; simp only [v.isLt, ↓reduceDIte] at this; exact this
  have hstats_fin : ∀ v : Fin d.ms,
      hL'_1.getD v.1 0 = d.AT.tree.height v ∧
      sL'_1.getD v.1 0 = d.AT.tree.size v ∧
      cL'_1.getD v.1 0 = (d.AT.component v).card :=
    fun v => ⟨(hwit_stats v).1, (hwit_stats v).2.1, (hwit_stats v).2.2.1⟩
  have hh1_len : hL'_1.length = d.h'.cap := hwit_inv.2.1
  have hs1_len : sL'_1.length = d.h'.cap := hwit_inv.2.2.1
  have hc1_len : cL'_1.length = d.h'.cap := hwit_inv.2.2.2.1
  have hcl_len_post : stF'.length = d.h'.cap * dynScl d.k := by rw [← hScl_eq]; exact hdyn_lens.2.2.2
  have hwit1_len : stF'_1.length = d.h'.cap * dynSwit d.k Q0 := by rw [← hSwit_eq]; exact hwit_inv.2.2.2.2.1
  have hexBin : ∃ hbin' : d.AT.tree.IsBinary,
      (∀ v : Fin d.ms,
        clStateRowRep cCl0 ell0 (d.AT.adhesion v)
          ((closureAutomaton cCl0 ell0).run (closureAutomaton_isSymmetric _ _)
            (BoundariedTD.ofAnnotatedTD d.AT) (BG := BG) ⟨d.hAT, Finset.empty_subset _, rfl⟩ hbin' v)
          (flatRow stF' (dynScl d.k) v.1)) ∧
      (∀ v : Fin d.ms,
        witStateRep ell0 d.s.n Q0 (d.AT.adhesion v)
          ((hornerWitnessAutomaton ell0 d.numColors d.s.colorMask d.φ).run
            (hornerWitnessAutomaton_isSymmetric _ _ _ _)
            (BoundariedTD.ofAnnotatedTD d.AT) (BG := BG) ⟨d.hAT, Finset.empty_subset _, rfl⟩ hbin' v)
          (flatRow stF'_1 (dynSwit d.k Q0) v.1)) :=
    ⟨hbin, fun v => by rw [← hScl_eq]; exact hcl_eq v, fun v => by rw [← hSwit_eq]; exact hwit_eq v⟩
  -- Rejoin `pAutScr` and restore `pWitCtx` / `autScr` expressions for postcondition:
  sep_apply (show Assn.block pAutScr (3 * (ell0 + 1) + witEvalScrWords ell0) *
      Assn.block (pAutScr + (3 * (ell0 + 1) + witEvalScrWords ell0))
        (autScrW - (3 * (ell0 + 1) + witEvalScrWords ell0)) =
      Assn.block pAutScr (3 * dynBagCap d.k + max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k)) (witEvalScrWords (dynEllAut d.k))) by
    rw [← Assn.block_add, show 3 * (ell0 + 1) + witEvalScrWords ell0 +
      (autScrW - (3 * (ell0 + 1) + witEvalScrWords ell0)) = autScrW by wr_omega, ← hAutScrW, ← hclScr])
  sep_apply (show Assn.list d.h'.pWitCtx witCtxL =
      Assn.list d.h'.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask (witnessDTA (dynEllAut d.k) d.numColors d.φ)) by rw [← hwc])
  have hcr_tot : Kcl * (botOrd0.length * (clEvW + ell0 + 2) + 1) +
      Kwit * (botOrd0.length * (witEvW + ell0 + 2) + 1) + 200 ≤
      (Kcl + Kwit + 250) * ((d.s.n + 1) * ccW) := by
    rw [hblen_ms, ← hClEvW, ← hWitEvW, ← hCCW]
    exact phase2b_credit_bound (numColors := d.numColors) (φ := d.φ) hcap_eq hms_le
  -- Hide `dynScl` and `clAutWrapScrWords` from `omega` in the final `return 0` step:
  clear hClEvW hWitEvW hCCW hclScr hAutScrW hwb_2b hcl_calls hwit_calls hwc hScl_eq hSwit_eq
    hcl_pre hwit_pre hdyn_lens hcl_inv hwit_inv hcl_stats hwit_stats hcl_eq hwit_eq
  revert hcl_len_post hexBin
  generalize dynScl d.k = SclG
  generalize clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k) = clScrG
  intro hcl_len_post hexBin
  sep_step -- return 0

end MinorDecomp.Dyn
