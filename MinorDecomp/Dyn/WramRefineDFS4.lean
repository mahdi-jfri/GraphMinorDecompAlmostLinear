module

public import MinorDecomp.Dyn.WramRefineDFS3
public import MinorDecomp.Dyn.WramProfileDFSDriver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Dyn.WramDynOpsUnifCl1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Lazy Top-Down Profile DFS Completion & Module (`WramRefineDFS4`)

Completes verification of `refOrOptChild`, `refProfChildrenFw`, `refComputeNodeProf`,
`refLazyDfsStep`, and `refLazyProfileDFS`, and assembles the deterministic Word-RAM module
`refineDfsMod` (`[Dyn2023, Lemma 4.23, Step 2]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `refOrOptChild_meets`, `refProfChildrenFw_meets`, `refComputeNodeProf_meets` -/

section RefComputeProfMeets

/-- Optional child-torso OR relation: if `zIdx = nid z` for some child `z` of `y`, ORs `H_z`;
otherwise leaves `R0` unchanged. -/
noncomputable def orOptChildRel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (X : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (nid : V → ℕ) (y : V) (zIdx : ℕ) (R0 : ℕ → ℕ → Bool) :
    ℕ → ℕ → Bool :=
  if h : ∃ z ∈ AT.tree.children y, nid z = zIdx then
    orChildTorsoRel X AT hAT y h.choose R0
  else R0

def refOrOptChildSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefCompProfIn V × ℕ × (ℕ → ℕ → Bool)) where
  pre := fun (d, zIdx, R0) args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pAdh : ℕ),
      ⌜args = [pCfg, pProfY, d.addrs.pBag + d.nid d.y * d.ro.B, (d.AT.bag d.y).card, zIdx, d.ro.cap, pAdh] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.y ∉ d.Tpref ∧
        (zIdx < d.ro.cap → ∃ z ∈ d.AT.tree.children d.y, zIdx = d.nid z)⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card R0) *
      Assn.block pAdh d.ro.B
  post := fun (d, zIdx, R0) args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pAdh : ℕ),
      ⌜args = [pCfg, pProfY, d.addrs.pBag + d.nid d.y * d.ro.B, (d.AT.bag d.y).card, zIdx, d.ro.cap, pAdh] ∧
        r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card
        (orOptChildRel d.X d.AT d.hAT d.nid d.y zIdx R0)) *
      Assn.block pAdh d.ro.B

theorem refOrOptChild_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f orChildP : ℕ} {Kch : ℕ}
    (hf : prog.procs[f]? = some (refOrOptChild orChildP))
    (hch : Meets ws prog orChildP ((refOrChildTorsoSpec (V := V) ws).withCost fun d _ =>
      Kch * refOrChildCost d.ro.c d.ro.ell)) :
    Meets ws prog f ((refOrOptChildSpec (V := V) ws).withCost fun (d, _, _) _ =>
      Kch * refOrChildCost d.ro.c d.ro.ell + 30) := by
  sep_enter ⟨d, zIdx, R0⟩ with hV hyNot hz_ex
  sep_words
  have h1_ws : 1 < 2 ^ ws := by have := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; wr_omega
  sep_step -- if z < cap
  · obtain ⟨z, hz_ch, rfl⟩ := hz_ex hcond
    have hpz : d.AT.tree.parent z = some d.y := (d.AT.tree.mem_children_iff).mp hz_ch
    have hzNot : z ∉ d.Tpref := fun hzP =>
      hyNot (d.AT.tree.ancestor_mem_of_isPrefix d.hpref hzP (d.AT.tree.ancestor_of_parent hpz))
    have hopt_eq : orOptChildRel d.X d.AT d.hAT d.nid d.y (d.nid z) R0 =
        orChildTorsoRel d.X d.AT d.hAT d.y z R0 := by
      unfold orOptChildRel
      have hex : ∃ w ∈ d.AT.tree.children d.y, d.nid w = d.nid z := ⟨z, hz_ch, rfl⟩
      rw [dite_eq_left hex]
      have huniq : hex.choose = z := hV.2.2.2.2.2.2.2.2.2.2.1 hex.choose_spec.2
      rw [huniq]
    sep_step from (⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.repMap, d.nid, d.qsOf, d.ro, d.addrs, d.y, z, R0⟩ : RefOrChildIn V)
    rw [hopt_eq]
    sep_step -- return 0
  · have hno : ¬ ∃ w ∈ d.AT.tree.children d.y, d.nid w = zIdx := by
      rintro ⟨w, _, hw⟩
      have := hV.2.2.2.2.2.2.2.2.2.2.2.1 w; wr_omega
    have hopt_eq : orOptChildRel d.X d.AT d.hAT d.nid d.y zIdx R0 = R0 := by
      unfold orOptChildRel; rw [dite_eq_right hno]
    rw [hopt_eq]
    sep_step -- return 0

private lemma filter_inX_eq_inter_sort {n : ℕ} {X B : Finset ℕ} {inX : List ℕ}
    (hinX : ∀ u < n, inX.getD u 0 = if u ∈ X then 1 else 0)
    (hB_n : ∀ u ∈ B, u < n) :
    (B.sort (· ≤ ·)).filter (fun v => decide (inX.getD v 0 = 1)) = (X ∩ B).sort (· ≤ ·) := by
  have h1 : ((B.sort (· ≤ ·)).filter fun v => decide (inX.getD v 0 = 1)).Pairwise (· < ·) :=
    (finset_sort_pairwise_lt B).filter _
  have h2 : ((X ∩ B).sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt (X ∩ B)
  refine list_eq_of_pairwise_lt_mem_iff h1 h2 fun v => ?_
  simp only [List.mem_filter, Finset.mem_sort, Finset.mem_inter, decide_eq_true_eq]
  constructor
  · rintro ⟨hvB, h1'⟩
    rw [hinX v (hB_n v hvB)] at h1'
    refine ⟨?_, hvB⟩
    by_contra hnot; simp [hnot] at h1'
  · rintro ⟨hvX, hvB⟩
    exact ⟨hvB, by rw [hinX v (hB_n v hvB), ite_eq_left hvX]⟩

private lemma orOptChildRel_children_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {X : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) {nid : V → ℕ} (hnid_inj : Function.Injective nid)
    {y : V} {lVal rVal : ℕ}
    (hch_sub : ∀ z ∈ AT.tree.children y, lVal = nid z ∨ rVal = nid z)
    (R1 : ℕ → ℕ → Bool) :
    let R2 := orOptChildRel X AT hAT nid y lVal R1
    let R3 := orOptChildRel X AT hAT nid y rVal R2
    ∀ i < (AT.bag y).card, ∀ j < (AT.bag y).card,
      R3 i j = (R1 i j || decide (∃ z ∈ AT.tree.children y,
        let bs := (AT.bag y).sort (· ≤ ·)
        s(bs.getD i 0, bs.getD j 0) ∈ (childTargetTorso X AT hAT z).edges ∩ pairFinset (AT.adhesion z))) := by
  intro R2 R3 i hi j hj
  have hbs_len : ((AT.bag y).sort (· ≤ ·)).length = (AT.bag y).card := Finset.length_sort _
  dsimp only [R3, R2, orOptChildRel]
  split_ifs with hrE hlE hlE2
  · unfold orChildTorsoRel; rw [Bool.or_assoc]; apply congrArg (R1 i j || ·)
    apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq, hbs_len, hi, hj, true_and]
    constructor
    · rintro (h | h)
      · exact ⟨hlE.choose, hlE.choose_spec.1, h⟩
      · exact ⟨hrE.choose, hrE.choose_spec.1, h⟩
    · rintro ⟨z, hz, hm⟩
      rcases hch_sub z hz with hzl | hzr
      · left; have : hlE.choose = z := hnid_inj (by rw [hlE.choose_spec.2, hzl]); rwa [this]
      · right; have : hrE.choose = z := hnid_inj (by rw [hrE.choose_spec.2, hzr]); rwa [this]
  · unfold orChildTorsoRel; apply congrArg (R1 i j || ·)
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hbs_len, hi, hj, true_and]
    constructor
    · intro h; exact ⟨hrE.choose, hrE.choose_spec.1, h⟩
    · rintro ⟨z, hz, hm⟩
      rcases hch_sub z hz with hzl | hzr
      · exfalso; exact hlE ⟨z, hz, hzl.symm⟩
      · have : hrE.choose = z := hnid_inj (by rw [hrE.choose_spec.2, hzr]); rwa [this]
  · unfold orChildTorsoRel; apply congrArg (R1 i j || ·)
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hbs_len, hi, hj, true_and]
    constructor
    · intro h; exact ⟨hlE2.choose, hlE2.choose_spec.1, h⟩
    · rintro ⟨z, hz, hm⟩
      rcases hch_sub z hz with hzl | hzr
      · have : hlE2.choose = z := hnid_inj (by rw [hlE2.choose_spec.2, hzl]); rwa [this]
      · exfalso; exact hrE ⟨z, hz, hzr.symm⟩
  · have hno_ch : ¬ ∃ z ∈ AT.tree.children y,
        let bs := (AT.bag y).sort (· ≤ ·)
        s(bs.getD i 0, bs.getD j 0) ∈
          (childTargetTorso X AT hAT z).edges ∩ pairFinset (AT.adhesion z) := by
      rintro ⟨z, hz, _⟩
      rcases hch_sub z hz with hzl | hzr
      · exact hlE2 ⟨z, hz, hzl.symm⟩
      · exact hrE ⟨z, hz, hzr.symm⟩
    rw [decide_eq_false hno_ch, Bool.or_false]

private lemma refProfChildrenFw_cost_le (c ell kY kX Kch Kfl Kfw : ℕ)
    (hkY : kY ≤ ell + 1) (hkX : kX ≤ ell + 1) :
    Kch * refOrChildCost c ell + Kch * refOrChildCost c ell +
      (45 * kY + 30) + Kfl * (kY + 1) +
      Kfw * (kY * (kY * (kY + 1) + kX + 1) + 1) + 160 ≤
      (2 * Kch + Kfl + 2 * Kfw + 260) * refComputeProfCost c ell := by
  wr_set B := ell + 1
  wr_set C := refComputeProfCost c ell
  have hB_pos : 0 < B := by wr_omega
  have hC_ch : refOrChildCost c ell ≤ C := by unfold C refComputeProfCost; dsimp only; wr_omega
  have hC_B3 : B * (B * (B + 1) + 1) + 1 ≤ C := by unfold C refComputeProfCost; dsimp only [B]; wr_omega
  have hC_pos : 1 ≤ C := by wr_omega
  have hC_fl : kY + 1 ≤ C := by
    have h2 : B ≤ B * (B + 1) := Nat.le_mul_of_pos_right B (by wr_omega)
    have h3 : B * (B + 1) + 1 ≤ B * (B * (B + 1) + 1) := Nat.le_mul_of_pos_left _ hB_pos
    wr_omega
  have hC_fw : kY * (kY * (kY + 1) + kX + 1) + 1 ≤ 2 * C := by
    have h2 : kY * (kY + 1) + kX + 1 ≤ 2 * (B * (B + 1) + 1) := by
      have : kY * (kY + 1) ≤ B * (B + 1) := Nat.mul_le_mul hkY (by wr_omega)
      have : B ≤ B * (B + 1) := Nat.le_mul_of_pos_right B (by wr_omega)
      wr_omega
    have h3 : kY * (kY * (kY + 1) + kX + 1) ≤ B * (2 * (B * (B + 1) + 1)) := Nat.mul_le_mul hkY h2
    have h4 : B * (2 * (B * (B + 1) + 1)) = 2 * (B * (B * (B + 1) + 1)) := by ring
    wr_omega
  have hC_zd : 45 * kY + 30 ≤ 75 * C := by wr_omega
  have m1 := Nat.mul_le_mul_left Kch hC_ch
  have m2 := Nat.mul_le_mul_left Kfl hC_fl
  have m3 := Nat.mul_le_mul_left Kfw hC_fw
  have hs : (2 * Kch + Kfl + 2 * Kfw + 260) * C =
    Kch * C + Kch * C + Kfl * C + Kfw * (2 * C) + 260 * C := by ring
  wr_omega

theorem refProfChildrenFw_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f optChP zeroDiagP filXP fwAllP : ℕ} {Kch Kfl Kfw : ℕ}
    (hf : prog.procs[f]? = some (refProfChildrenFw optChP zeroDiagP filXP fwAllP))
    (hopt : Meets ws prog optChP ((refOrOptChildSpec (V := V) ws).withCost fun (d, _, _) _ =>
      Kch * refOrChildCost d.ro.c d.ro.ell))
    (hzd : Meets ws prog zeroDiagP ((refZeroDiagSpec ws).withCost fun (kB, _) _ => 45 * kB + 30))
    (hfil : Meets ws prog filXP ((cqFilterInXSpec ws).withCost fun (bs, _, _) _ => Kfl * (bs.length + 1)))
    (hfw : Meets ws prog fwAllP ((clFwAllSpec ws).withCost fun (_, vList, A) _ =>
      Kfw * (vList.length * (vList.length * (vList.length + 1) + A.card + 1) + 1))) :
    Meets ws prog f ((refProfChildrenFwSpec (V := V) ws).withCost fun (d, _) _ =>
      (2 * Kch + Kfl + 2 * Kfw + 260) * refComputeProfCost d.ro.c d.ro.ell) := by
  sep_enter ⟨d, R1⟩ with hV hpy hyNot hR1
  have hV_keep := hV
  rcases hV with ⟨_, hleft_l, hright_l, hbl_l, hbag_l, _, _, hinX_l,
    hinX_ok, _, hnid_inj, hnid_lt, hbag_B, hbag_n, hbl_ok, hbag_ok, _,
    _, hch_ok, _, hws⟩
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_apply (show Assn.block pScr (2 * d.ro.B) =
    ⨆ scr0 : List ℕ, ⌜scr0.length = 2 * d.ro.B⌝ * Assn.list pScr scr0 from rfl)
  sep_words
  wr_set B := d.ro.B; wr_set yIdx := d.nid d.y
  have hy_cap : yIdx < d.ro.cap := hnid_lt d.y
  have hB_pos : 0 < B := by dsimp only [B, RefDfsROData.B]; wr_omega
  have hpScr_end : pScr + 2 * B ≤ 2 ^ ws := by
    have := ‹scr0 ≠ [] → pScr + scr0.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by dsimp only [B] at hB_pos; wr_omega))
    dsimp only [B]; wr_omega
  sep_apply (Assn.list_le_block (a := pScr) ‹scr0.length = 2 * d.ro.B›)
  have hpCfg_end : pCfg + 16 ≤ 2 ^ ws := by have := hwords (by simp [refDfsCfgList]); simp [refDfsCfgList] at this; wr_omega
  have hpL_end : d.addrs.pLeft + d.ro.cap ≤ 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_end : d.addrs.pRight + d.ro.cap ≤ 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_end : d.addrs.pBagLen + d.ro.cap ≤ 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : d.addrs.pBag + d.ro.cap * B ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by rw [hbag_l]; exact Nat.mul_pos (by wr_omega) hB_pos)); wr_omega
  have hcapB_le : d.ro.cap * B ≤ d.ro.cap * (B * B) := Nat.mul_le_mul_left _ (Nat.le_mul_self B)
  have hyB_lt : yIdx * B < d.ro.cap * B := Nat.mul_lt_mul_of_pos_right hy_cap hB_pos
  have hB2_le : B * B ≤ d.ro.cap * (B * B) := Nat.le_mul_of_pos_left _ (by wr_omega)
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) =
    Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] from rfl)
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcap; subst cap
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hB_1; subst B_1
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLeft; subst pLeft
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpRight; subst pRight
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBagLen; subst pBagLen
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBag; subst pBag
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpInX; subst pInX
  sep_apply (show Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] =
    Assn.list pCfg (refDfsCfgList d.ro d.addrs) from rfl)
  have hkY_get : d.ro.blList[yIdx]'(by wr_omega) = (d.AT.bag d.y).card := by
    rw [← hbl_ok d.y]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  wr_set lVal := d.ro.leftList.getD yIdx d.ro.cap
  wr_set rVal := d.ro.rightList.getD yIdx d.ro.cap
  have hl_get : d.ro.leftList[yIdx]'(by wr_omega) = lVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hr_get : d.ro.rightList[yIdx]'(by wr_omega) = rVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hpBagY_ws : d.addrs.pBag + yIdx * d.ro.B < 2 ^ ws := by
    dsimp only [B] at hpBag_end hyB_lt; wr_omega
  have hpScrB_ws : pScr + d.ro.B < 2 ^ ws := by
    dsimp only [B] at hpScr_end hB_pos; wr_omega
  sep_step; rw [hkY_get] at hkB; subst hkB
  sep_step; subst pBagY
  sep_step; rw [hl_get] at hl; subst hl
  sep_apply (show Assn.block pScr (2 * B) = Assn.block pScr B * Assn.block (pScr + B) B from by
    rw [show 2 * B = B + B by wr_omega, Assn.block_add])
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  have hchY := hch_ok d.y
  have hl_ch : lVal < d.ro.cap → ∃ z ∈ d.AT.tree.children d.y, lVal = d.nid z := hchY.1
  have hr_ch : rVal < d.ro.cap → ∃ z ∈ d.AT.tree.children d.y, rVal = d.nid z := hchY.2.1
  sep_step from (d, lVal, R1) -- optChP on left child
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_step; rw [hr_get] at hr; subst hr
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  wr_set R2 := orOptChildRel d.X d.AT d.hAT d.nid d.y lVal R1
  sep_step from (d, rVal, R2) -- optChP on right child
  wr_set R3 := orOptChildRel d.X d.AT d.hAT d.nid d.y rVal R2
  have hws_zd : (d.AT.bag d.y).card * (d.AT.bag d.y).card + 16 < 2 ^ ws := by
    have : (d.AT.bag d.y).card * (d.AT.bag d.y).card ≤ B * B := Nat.mul_le_mul (hbag_B d.y) (hbag_B d.y)
    wr_omega
  sep_step from ((d.AT.bag d.y).card, R3) -- zeroDiagP
  have hR3_fin := orOptChildRel_children_eq (X := d.X) d.hAT hnid_inj (lVal := lVal) (rVal := rVal) hchY.2.2.1 R1
  sep_apply (show Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card (fun i j => if i = j then false else R3 i j)) =
      Assn.list pProfY (encodeBoolMat ((d.AT.bag d.y).sort (· ≤ ·)).length
        (fwRel (localProfileGraph d.X d.AT d.hAT d.x d.y) ((d.AT.bag d.y).sort (· ≤ ·)) (d.X ∩ d.AT.bag d.y) 0)) from by
    rw [Finset.length_sort]
    have h := localProfile_zeroDiag_eq_fwRel0 d.hAT R1 R3 hR1 hR3_fin
    dsimp only at h; rw [Finset.length_sort] at h; exact congrArg (Assn.list pProfY) h)
  -- Now filter `X ∩ bag(y)` and run `clFwAll`!
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  have hUnusedFw :
      Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pPar d.ro.parList *
      Assn.list d.addrs.pLeft d.ro.leftList * Assn.list d.addrs.pRight d.ro.rightList *
      Assn.list d.addrs.pBagLen d.ro.blList * Assn.list d.addrs.pEdges d.ro.edgesFlat *
      Assn.list d.addrs.pClState d.ro.clStateFlat * Assn.block pScr B =
      flatFrameAtom (Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pPar d.ro.parList *
        Assn.list d.addrs.pLeft d.ro.leftList * Assn.list d.addrs.pRight d.ro.rightList *
        Assn.list d.addrs.pBagLen d.ro.blList * Assn.list d.addrs.pEdges d.ro.edgesFlat *
        Assn.list d.addrs.pClState d.ro.clStateFlat * Assn.block pScr B) := by rw [flatFrameAtom_def]
  sep_apply hUnusedFw
  sep_apply (assn_flat_split_row d.addrs.pBag hbag_l hy_cap)
  sep_apply (show Assn.list (d.addrs.pBag + yIdx * B) (flatRow d.ro.bagFlat B yIdx) =
    Assn.list (d.addrs.pBag + yIdx * B) ((d.AT.bag d.y).sort (· ≤ ·)) *
    Assn.list (d.addrs.pBag + yIdx * B + (d.AT.bag d.y).card) (List.replicate (B - (d.AT.bag d.y).card) 0) from by
    rw [hbag_ok d.y, assn_encodeBagRow_split])
  sep_step; subst pXBag
  have hby_len : ((d.AT.bag d.y).sort (· ≤ ·)).length = (d.AT.bag d.y).card := Finset.length_sort _
  have hby_le_B : ((d.AT.bag d.y).sort (· ≤ ·)).length ≤ B := by rw [hby_len]; exact hbag_B d.y
  have hby_nodup : ((d.AT.bag d.y).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hA_sub : ∀ v ∈ d.X ∩ d.AT.bag d.y, v ∈ (d.AT.bag d.y).sort (· ≤ ·) := fun v hv =>
    (Finset.mem_sort _).mpr (Finset.mem_inter.mp hv).2
  have hby_n : ∀ v ∈ (d.AT.bag d.y).sort (· ≤ ·), v < d.ro.inX.length := fun v hv => by
    rw [hinX_l]; exact hbag_n d.y v ((Finset.mem_sort _).mp hv)
  have hws_fil : B + d.ro.inX.length + 16 < 2 ^ ws := by wr_omega
  sep_step from ((d.AT.bag d.y).sort (· ≤ ·), d.ro.inX, B) -- kX := filXP(...)
  have hfil_eq : ((d.AT.bag d.y).sort (· ≤ ·)).filter (fun v => decide (d.ro.inX.getD v 0 = 1)) =
      (d.X ∩ d.AT.bag d.y).sort (· ≤ ·) :=
    filter_inX_eq_inter_sort hinX_ok (hbag_n d.y)
  rw [hfil_eq, Finset.length_sort] at hkX ⊢; subst hkX
  have hws_fw : ((d.AT.bag d.y).sort (· ≤ ·)).length * ((d.AT.bag d.y).sort (· ≤ ·)).length +
      (d.X ∩ d.AT.bag d.y).card + 32 < 2 ^ ws := by
    rw [hby_len]
    have h1 : (d.AT.bag d.y).card * (d.AT.bag d.y).card ≤ B * B := Nat.mul_le_mul (hbag_B d.y) (hbag_B d.y)
    have h2 : (d.X ∩ d.AT.bag d.y).card ≤ B := le_trans (Finset.card_le_card Finset.inter_subset_right) (hbag_B d.y)
    wr_omega
  sep_step from (localProfileGraph d.X d.AT d.hAT d.x d.y, (d.AT.bag d.y).sort (· ≤ ·), d.X ∩ d.AT.bag d.y)
  -- Re-pack `bagFlat`, `RefDfsROHeap`, and `pScr (2 * B)`!
  sep_apply (show Assn.list (d.addrs.pBag + yIdx * B) ((d.AT.bag d.y).sort (· ≤ ·)) *
      Assn.list (d.addrs.pBag + yIdx * B + (d.AT.bag d.y).card) (List.replicate (B - (d.AT.bag d.y).card) 0) =
    Assn.list (d.addrs.pBag + yIdx * B) (flatRow d.ro.bagFlat B yIdx) from by
    rw [hbag_ok d.y, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row d.addrs.pBag hbag_l hy_cap).symm
  sep_apply hUnusedFw.symm
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  have hXB_le : (d.X ∩ d.AT.bag d.y).card ≤ B := le_trans (Finset.card_le_card Finset.inter_subset_right) (hbag_B d.y)
  have hXB_len : ((d.X ∩ d.AT.bag d.y).sort (· ≤ ·)).length = (d.X ∩ d.AT.bag d.y).card := Finset.length_sort _
  sep_apply (show Assn.block pScr B *
      (Assn.list (pScr + B) ((d.X ∩ d.AT.bag d.y).sort (· ≤ ·)) *
       Assn.block (pScr + B + (d.X ∩ d.AT.bag d.y).card) (B - (d.X ∩ d.AT.bag d.y).card)) ≤
      Assn.block pScr (2 * B) from by
    calc _ ≤ Assn.block pScr B *
              (Assn.block (pScr + B) (d.X ∩ d.AT.bag d.y).card *
               Assn.block (pScr + B + (d.X ∩ d.AT.bag d.y).card) (B - (d.X ∩ d.AT.bag d.y).card)) :=
            Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le (Assn.list_le_block hXB_len) le_rfl)
      _ = Assn.block pScr B * Assn.block (pScr + B) B := by rw [← Assn.block_add, Nat.add_sub_of_le hXB_le]
      _ = Assn.block pScr (2 * B) := by rw [← Assn.block_add, show B + B = 2 * B by wr_omega])
  have htot := refProfChildrenFw_cost_le d.ro.c d.ro.ell (d.AT.bag d.y).card (d.X ∩ d.AT.bag d.y).card
    Kch Kfl Kfw (hbag_B d.y) hXB_le
  have htot' : Kch * refOrChildCost d.ro.c d.ro.ell + Kch * refOrChildCost d.ro.c d.ro.ell +
      (45 * (d.AT.bag d.y).card + 30) + Kfl * ((d.AT.bag d.y).card + 1) +
      Kfw * (((d.AT.bag d.y).sort (· ≤ ·)).length * (((d.AT.bag d.y).sort (· ≤ ·)).length *
        (((d.AT.bag d.y).sort (· ≤ ·)).length + 1) + (d.X ∩ d.AT.bag d.y).card + 1) + 1) + 160 ≤
      (2 * Kch + Kfl + 2 * Kfw + 260) * refComputeProfCost d.ro.c d.ro.ell := by
    simpa only [hby_len] using htot
  sep_step -- return 0

theorem refComputeNodeProf_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f initParP chFwP : ℕ} {K1 K2 : ℕ}
    (hf : prog.procs[f]? = some (refComputeNodeProf initParP chFwP))
    (h1 : Meets ws prog initParP ((refProfInitParentSpec (V := V) ws).withCost fun d _ =>
      K1 * (d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) + 1)))
    (h2 : Meets ws prog chFwP ((refProfChildrenFwSpec (V := V) ws).withCost fun (d, _) _ =>
      K2 * refComputeProfCost d.ro.c d.ro.ell)) :
    Meets ws prog f ((refComputeNodeProfSpec (V := V) ws).withCost fun d _ =>
      (K1 + K2 + 80) * refComputeProfCost d.ro.c d.ro.ell) := by
  sep_enter d with hV hprof_len hpy hyNot hpx
  have hV_keep := hV
  wr_set B := d.ro.B; wr_set xIdx := d.nid d.x; wr_set yIdx := d.nid d.y
  have hx_cap : xIdx < d.ro.cap := hV.2.2.2.2.2.2.2.2.2.2.2.1 d.x
  have hy_cap : yIdx < d.ro.cap := hV.2.2.2.2.2.2.2.2.2.2.2.1 d.y
  have hxy_ne : xIdx ≠ yIdx := fun heq => by
    have h1' := hV.2.2.2.2.2.2.2.2.2.2.1 heq
    have hd := d.AT.tree.depth_eq_succ_of_parent hpy; rw [← h1'] at hd; wr_omega
  have hB_pos : 0 < B := by dsimp only [B, RefDfsROData.B]; wr_omega
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_words
  have hpCfg_end : pCfg + 16 ≤ 2 ^ ws := by have := hwords (by simp [refDfsCfgList]); simp [refDfsCfgList] at this; wr_omega
  have hpProf_end : d.addrs.pProfFlat + d.ro.cap * (B * B) ≤ 2 ^ ws := by
    have := hwords_10 (List.ne_nil_of_length_pos (by rw [hprof_len]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos))); wr_omega
  have hxB2_lt : xIdx * (B * B) < d.ro.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos)
  have hyB2_lt : yIdx * (B * B) < d.ro.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hy_cap (Nat.mul_pos hB_pos hB_pos)
  have hxProf_ws : d.addrs.pProfFlat + d.nid d.x * (d.ro.B * d.ro.B) < 2 ^ ws := by
    dsimp only [B, xIdx] at hxB2_lt hpProf_end; wr_omega
  -- the offset and pointer for node `y`'s profile row fit in a word
  have hyB2_ws : yIdx * (d.ro.B * d.ro.B) < 2 ^ ws := by
    dsimp only [B] at hyB2_lt hpProf_end; wr_omega
  have hyProf_ws : d.addrs.pProfFlat + yIdx * (d.ro.B * d.ro.B) < 2 ^ ws := by
    dsimp only [B] at hyB2_lt hpProf_end; wr_omega
  have hB2_ws : d.ro.B * d.ro.B < 2 ^ ws := by
    have h1 := Nat.le_mul_of_pos_left (d.ro.B * d.ro.B) (show 0 < d.ro.cap by wr_omega)
    have h2 := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; wr_omega
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) =
    Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] from rfl)
  sep_step; subst B_1
  sep_step; subst pProfFlat
  sep_step; subst pProfY
  sep_apply (show Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] =
    Assn.list pCfg (refDfsCfgList d.ro d.addrs) from rfl)
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  -- Split `pProfFlat` around `xIdx` and `yIdx` using `exists_frame_flat_two_rows_update`:
  wr_set bs := (d.AT.bag d.y).sort (· ≤ ·)
  wr_set newMat := encodeBoolMat bs.length (fwRel (localProfileGraph d.X d.AT d.hAT d.x d.y) bs (d.X ∩ d.AT.bag d.y) bs.length)
  wr_set rowY_new := newMat ++ (flatRow d.profFlat (B * B) yIdx).drop ((d.AT.bag d.y).card * (d.AT.bag d.y).card)
  have hkX2_le : (d.AT.bag d.x).card * (d.AT.bag d.x).card ≤ B * B :=
    Nat.mul_le_mul (hV.2.2.2.2.2.2.2.2.2.2.2.2.1 d.x) (hV.2.2.2.2.2.2.2.2.2.2.2.2.1 d.x)
  have hkY2_le : (d.AT.bag d.y).card * (d.AT.bag d.y).card ≤ B * B :=
    Nat.mul_le_mul (hV.2.2.2.2.2.2.2.2.2.2.2.2.1 d.y) (hV.2.2.2.2.2.2.2.2.2.2.2.2.1 d.y)
  have hrowY_new_len : rowY_new.length = B * B := by
    rw [List.length_append, encodeBoolMat_length, Finset.length_sort, List.length_drop,
      flatRow_length hprof_len hy_cap]; wr_omega
  obtain ⟨Fprof, hFp_pre, hFp_post⟩ := exists_frame_flat_two_rows_update d.addrs.pProfFlat
    hprof_len hrowY_new_len hx_cap hy_cap hxy_ne
  sep_apply hFp_pre
  -- Split row `x` and row `y` into `take (k*k)` and `drop (k*k)`:
  have hrx_split : Assn.list (d.addrs.pProfFlat + xIdx * (B * B)) (flatRow d.profFlat (B * B) xIdx) =
      Assn.list (d.addrs.pProfFlat + xIdx * (B * B)) ((flatRow d.profFlat (B * B) xIdx).take ((d.AT.bag d.x).card * (d.AT.bag d.x).card)) *
      Assn.list (d.addrs.pProfFlat + xIdx * (B * B) + (d.AT.bag d.x).card * (d.AT.bag d.x).card)
        ((flatRow d.profFlat (B * B) xIdx).drop ((d.AT.bag d.x).card * (d.AT.bag d.x).card)) := by
    conv_lhs => rw [← List.take_append_drop ((d.AT.bag d.x).card * (d.AT.bag d.x).card) (flatRow d.profFlat (B * B) xIdx)]
    rw [Assn.list_append, List.length_take, flatRow_length hprof_len hx_cap, Nat.min_eq_left hkX2_le]
  have hry_split : Assn.list (d.addrs.pProfFlat + yIdx * (B * B)) (flatRow d.profFlat (B * B) yIdx) =
      Assn.list (d.addrs.pProfFlat + yIdx * (B * B)) ((flatRow d.profFlat (B * B) yIdx).take ((d.AT.bag d.y).card * (d.AT.bag d.y).card)) *
      Assn.list (d.addrs.pProfFlat + yIdx * (B * B) + (d.AT.bag d.y).card * (d.AT.bag d.y).card)
        ((flatRow d.profFlat (B * B) yIdx).drop ((d.AT.bag d.y).card * (d.AT.bag d.y).card)) := by
    conv_lhs => rw [← List.take_append_drop ((d.AT.bag d.y).card * (d.AT.bag d.y).card) (flatRow d.profFlat (B * B) yIdx)]
    rw [Assn.list_append, List.length_take, flatRow_length hprof_len hy_cap, Nat.min_eq_left hkY2_le]
  sep_apply hrx_split
  sep_apply hry_split
  have hty_len : ((flatRow d.profFlat (B * B) yIdx).take ((d.AT.bag d.y).card * (d.AT.bag d.y).card)).length =
      (d.AT.bag d.y).card * (d.AT.bag d.y).card := by
    rw [List.length_take, flatRow_length hprof_len hy_cap, Nat.min_eq_left hkY2_le]
  sep_apply (Assn.list_le_block (a := d.addrs.pProfFlat + yIdx * (B * B)) hty_len)
  sep_apply (show Assn.block pScr (2 * B) = Assn.block pScr B * Assn.block (pScr + B) B from by
    rw [show 2 * B = B + B by wr_omega, Assn.block_add])
  sep_step from d -- initParP
  sep_apply (show Assn.block pScr B * Assn.block (pScr + B) B = Assn.block pScr (2 * B) from by
    rw [← Assn.block_add, show B + B = 2 * B by wr_omega])
  sep_step from (d, R1) -- chFwP
  sep_apply hrx_split.symm
  have hry_new_join : Assn.list (d.addrs.pProfFlat + yIdx * (B * B)) newMat *
      Assn.list (d.addrs.pProfFlat + yIdx * (B * B) + (d.AT.bag d.y).card * (d.AT.bag d.y).card)
        ((flatRow d.profFlat (B * B) yIdx).drop ((d.AT.bag d.y).card * (d.AT.bag d.y).card)) =
      Assn.list (d.addrs.pProfFlat + yIdx * (B * B)) rowY_new := by
    rw [show rowY_new = newMat ++ (flatRow d.profFlat (B * B) yIdx).drop ((d.AT.bag d.y).card * (d.AT.bag d.y).card) from rfl,
      Assn.list_append, encodeBoolMat_length, Finset.length_sort]
  sep_apply hry_new_join
  sep_apply hFp_post.symm
  sep_apply (show Assn.list d.addrs.pProfFlat (flatSetRow d.profFlat (B * B) yIdx rowY_new) =
      Assn.list d.addrs.pProfFlat (setNodeProfModel d.X d.AT d.hAT d.ro.B d.nid d.profFlat d.x d.y) from rfl)
  have hC1 : d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) + 1 ≤ refComputeProfCost d.ro.c d.ro.ell := by
    unfold refComputeProfCost; dsimp only [RefDfsROData.B]; wr_omega
  have hCpos : 1 ≤ refComputeProfCost d.ro.c d.ro.ell := by unfold refComputeProfCost; dsimp only; wr_omega
  have htot : K1 * (d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) + 1) + K2 * refComputeProfCost d.ro.c d.ro.ell + 60 ≤
      (K1 + K2 + 80) * refComputeProfCost d.ro.c d.ro.ell := by
    have m1 := Nat.mul_le_mul_left K1 hC1
    have hs : (K1 + K2 + 80) * refComputeProfCost d.ro.c d.ro.ell =
      K1 * refComputeProfCost d.ro.c d.ro.ell + K2 * refComputeProfCost d.ro.c d.ro.ell +
      80 * refComputeProfCost d.ro.c d.ro.ell := by ring
    wr_omega
  sep_step -- return 0

end RefComputeProfMeets

/-! ## Section 2: Lazy Top-Down Blockage DFS (`refLazyDfsStep`, `refLazyProfileDFS`, `refineDfsMod`) -/

section RefLazyDFS

/-- One popped-node step of lazy top-down blockage DFS (`O(refComputeProfCost c ell)`):
pops `u` from `pStack`, lazily computes `profile(u)` into `pProfFlat[u]` via `compProfP`,
and delegates blockage testing / child pushing to `cqProfileDfsStep` (`stepCoreP`). -/
wram_def refLazyDfsStep (compProfP stepCoreP : ℕ)
    (pCfg, pStack, top, pExp, nExp, pBlk, nBlk, pRes, pScr) {
  top1 := top - 1
  u := mem[pStack + top1]
  _r := compProfP(pCfg, u, pScr)
  cap := mem[pCfg + 2]
  B := mem[pCfg + 3]
  pLeft := mem[pCfg + 8]
  pRight := mem[pCfg + 9]
  pBagLen := mem[pCfg + 10]
  pBag := mem[pCfg + 11]
  pInX := mem[pCfg + 14]
  pProfFlat := mem[pCfg + 15]
  _r := stepCoreP(pLeft, pRight, pBagLen, pBag, pInX, pProfFlat,
    pStack, top, pExp, nExp, pBlk, nBlk, pRes, cap, B)
  return 0
}

/-- Outer lazy top-down blockage DFS loop (`[Dyn2023, Lemma 4.23, Step 2]`):
repeatedly invokes `stepP` while `0 < top`, returning final `nExp` and writing `(0, nExp, nBlk)`
into `pRes[0..3)`. -/
wram_def refLazyProfileDFS (stepP : ℕ)
    (pCfg, pStack, top0, pExp, nExp0, pBlk, nBlk0, pRes, pScr) {
  top := top0
  nExp := nExp0
  nBlk := nBlk0
  while 0 < top {
    _r := stepP(pCfg, pStack, top, pExp, nExp, pBlk, nBlk, pRes, pScr)
    top := mem[pRes]
    nExp := mem[pRes + 1]
    nBlk := mem[pRes + 2]
  }
  return nExp
}

/-- Mutable state of `refLazyProfileDFS`: DFS stacks/outputs plus the lazily updated `profFlat`. -/
structure RefLazyDfsState where
  dfs : CqDfsState
  profFlat : List ℕ

/-- Pure one-step model of `refLazyDfsStep`. -/
noncomputable def refLazyDfsStepModel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (X : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (nid : V → ℕ) (ro : RefDfsROData)
    (x y : V) (st : RefLazyDfsState) : RefLazyDfsState :=
  let prof' := setNodeProfModel X AT hAT ro.B nid st.profFlat x y
  let dfs' := cqDfsStepModel ro.cap ro.B ro.leftList ro.rightList ro.blList ro.bagFlat ro.inX prof' st.dfs
  ⟨dfs', prof'⟩

structure RefLazyDfsStepIn (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph ℕ
  VG : Finset ℕ
  X : Finset ℕ
  AT : AnnotatedTD V
  hAT : AT.IsAnnotatedTD G VG
  Tpref : Finset V
  hpref : AT.tree.IsPrefix Tpref
  repMap : V → ClosureState
  nid : V → ℕ
  qsOf : V → List (ℕ × FinGraph)
  ro : RefDfsROData
  addrs : RefDfsAddrs
  st : RefLazyDfsState
  x : V
  y : V

def RefLazyDfsStepPre {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) (d : RefLazyDfsStepIn V) : Prop :=
  RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
  d.st.profFlat.length = d.ro.cap * (d.ro.B * d.ro.B) ∧
  0 < d.st.dfs.top ∧ d.st.dfs.top + 1 ≤ d.ro.cap ∧
  d.st.dfs.stack.length = d.ro.cap ∧ d.st.dfs.explored.length = d.ro.cap ∧
  d.st.dfs.blocks.length = d.ro.cap ∧
  d.st.dfs.nExp < d.ro.cap ∧ d.st.dfs.nBlk < d.ro.cap ∧
  d.st.dfs.stack.getD (d.st.dfs.top - 1) 0 = d.nid d.y ∧
  d.AT.tree.parent d.y = some d.x ∧ d.y ∉ d.Tpref ∧
  ProfRowValid d.G d.VG d.X d.AT d.ro.B d.st.profFlat d.nid d.x

def refLazyDfsStepSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefLazyDfsStepIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pStack, d.st.dfs.top, pExp, d.st.dfs.nExp, pBlk, d.st.dfs.nBlk, pRes, pScr] ∧
        pRes + 3 < 2 ^ ws ∧ RefLazyDfsStepPre ws d⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat d.st.profFlat *
      Assn.list pStack d.st.dfs.stack * Assn.list pExp d.st.dfs.explored *
      Assn.list pBlk d.st.dfs.blocks * Assn.block pRes 3 * Assn.block pScr (2 * d.ro.B)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ),
      let st' := refLazyDfsStepModel d.X d.AT d.hAT d.nid d.ro d.x d.y d.st
      ⌜args = [pCfg, pStack, d.st.dfs.top, pExp, d.st.dfs.nExp, pBlk, d.st.dfs.nBlk, pRes, pScr]⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat st'.profFlat *
      Assn.list pStack st'.dfs.stack * Assn.list pExp st'.dfs.explored *
      Assn.list pBlk st'.dfs.blocks *
      Assn.list pRes [st'.dfs.top, st'.dfs.nExp, st'.dfs.nBlk] * Assn.block pScr (2 * d.ro.B)

private lemma encodeBoolMat_mem_zero_one (k : ℕ) (R : ℕ → ℕ → Bool) :
    ∀ b ∈ encodeBoolMat k R, b = 0 ∨ b = 1 := by
  intro b hb
  unfold encodeBoolMat at hb
  simp only [List.mem_map] at hb
  rcases hb with ⟨_, _, _, _, rfl⟩
  cases R _ _ <;> simp

theorem refLazyDfsStep_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f compProfP stepCoreP : ℕ} {Kcp Kchk : ℕ}
    (hf : prog.procs[f]? = some (refLazyDfsStep compProfP stepCoreP))
    (hcp : Meets ws prog compProfP ((refComputeNodeProfSpec (V := V) ws).withCost fun d _ =>
      Kcp * refComputeProfCost d.ro.c d.ro.ell))
    (hstepC : Meets ws prog stepCoreP ((cqProfileDfsStepSpec ws).withCost fun d _ =>
      Kchk * (d.B * (d.B + 1) + 1) + 220)) :
    Meets ws prog f ((refLazyDfsStepSpec (V := V) ws).withCost fun d _ =>
      (Kcp + Kchk + 340) * refComputeProfCost d.ro.c d.ro.ell) := by
  sep_enter d with hpRes_ws hpre
  rcases hpre with ⟨hV, hprof_len, htop_pos, htop_cap, hst_l, hexp_l, hblk_l, hnExp_lt, hnBlk_lt,
    hu_eq, hpy, hyNot, hpx⟩
  sep_words
  wr_set top1 := d.st.dfs.top - 1
  wr_set yIdx := d.nid d.y
  wr_set B := d.ro.B
  have hy_cap : yIdx < d.ro.cap := hV.2.2.2.2.2.2.2.2.2.2.2.1 d.y
  have hB_pos : 0 < B := by dsimp only [B, RefDfsROData.B]; wr_omega
  have hu_get : d.st.dfs.stack[top1]'(by wr_omega) = yIdx := by rw [← hu_eq]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hpS_end : pStack + d.ro.cap ≤ 2 ^ ws := by
    have := ‹d.st.dfs.stack ≠ [] → pStack + d.st.dfs.stack.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have h1_ws : 1 < 2 ^ ws := by have := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; wr_omega
  sep_step; subst top1_1
  sep_step; rw [hu_get] at hu; subst hu
  sep_step from (⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.hpref, d.repMap, d.nid, d.qsOf, d.ro, d.addrs,
    d.st.profFlat, d.x, d.y⟩ : RefCompProfIn V)
  wr_set prof' := setNodeProfModel d.X d.AT d.hAT B d.nid d.st.profFlat d.x d.y
  have hkY_le : (d.AT.bag d.y).card ≤ B := hV.2.2.2.2.2.2.2.2.2.2.2.2.1 d.y
  have hkY2_le : (d.AT.bag d.y).card * (d.AT.bag d.y).card ≤ B * B := Nat.mul_le_mul hkY_le hkY_le
  have hrl : (encodeBoolMat ((d.AT.bag d.y).sort (· ≤ ·)).length
      (fwRel (localProfileGraph d.X d.AT d.hAT d.x d.y) ((d.AT.bag d.y).sort (· ≤ ·))
        (d.X ∩ d.AT.bag d.y) ((d.AT.bag d.y).sort (· ≤ ·)).length) ++
      (flatRow d.st.profFlat (B * B) yIdx).drop ((d.AT.bag d.y).card * (d.AT.bag d.y).card)).length = B * B := by
    rw [List.length_append, encodeBoolMat_length, Finset.length_sort, List.length_drop,
      flatRow_length hprof_len hy_cap]; wr_omega
  have hprof'_len : prof'.length = d.ro.cap * (B * B) := flatSetRow_length hprof_len hrl hy_cap
  have hprof'_row : (flatRow prof' (B * B) yIdx).take ((d.AT.bag d.y).card * (d.AT.bag d.y).card) =
      encodeBoolMat ((d.AT.bag d.y).sort (· ≤ ·)).length
        (fwRel (localProfileGraph d.X d.AT d.hAT d.x d.y) ((d.AT.bag d.y).sort (· ≤ ·))
          (d.X ∩ d.AT.bag d.y) ((d.AT.bag d.y).sort (· ≤ ·)).length) := by
    dsimp only [prof', setNodeProfModel]
    rw [flatRow_flatSetRow_self hprof_len hrl hy_cap,
      List.take_append_of_le_length (by rw [encodeBoolMat_length, Finset.length_sort])]
    rw [show (d.AT.bag d.y).card * (d.AT.bag d.y).card =
      (encodeBoolMat ((d.AT.bag d.y).sort (· ≤ ·)).length
        (fwRel (localProfileGraph d.X d.AT d.hAT d.x d.y) ((d.AT.bag d.y).sort (· ≤ ·))
          (d.X ∩ d.AT.bag d.y) ((d.AT.bag d.y).sort (· ≤ ·)).length)).length from
      by rw [encodeBoolMat_length, Finset.length_sort], List.take_length]
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_words
  have hws := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpCfg_end : pCfg + 16 ≤ 2 ^ ws := by
    have := ‹refDfsCfgList d.ro d.addrs ≠ [] → pCfg + (refDfsCfgList d.ro d.addrs).length ≤ 2 ^ ws›
      (by simp [refDfsCfgList])
    simp [refDfsCfgList] at this; wr_omega
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) =
    Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] from rfl)
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcap; subst cap
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hB_1; subst B_1
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLeft; subst pLeft
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpRight; subst pRight
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBagLen; subst pBagLen
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBag; subst pBag
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpInX; subst pInX
  sep_step; subst pProfFlat
  sep_apply (show Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] =
    Assn.list pCfg (refDfsCfgList d.ro d.addrs) from rfl)
  have hUnusedStep :
      Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pPar d.ro.parList *
      Assn.list d.addrs.pEdges d.ro.edgesFlat * Assn.list d.addrs.pClState d.ro.clStateFlat *
      Assn.block pScr (2 * d.ro.B) =
      flatFrameAtom (Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pPar d.ro.parList *
        Assn.list d.addrs.pEdges d.ro.edgesFlat * Assn.list d.addrs.pClState d.ro.clStateFlat *
        Assn.block pScr (2 * d.ro.B)) := by rw [flatFrameAtom_def]
  sep_apply hUnusedStep
  have hbl_getD : d.ro.blList.getD yIdx 0 = (d.AT.bag d.y).card := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d.y
  have hcq_pre : CqDfsStepPre ws ⟨d.ro.cap, d.ro.B, d.ro.leftList, d.ro.rightList, d.ro.blList,
      d.ro.bagFlat, d.ro.inX, prof', d.st.dfs⟩ := by
    refine ⟨htop_pos, by dsimp only; wr_omega, hst_l, hexp_l, hblk_l, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      hV.2.2.2.2.1, hprof'_len, by dsimp only; rw [hu_eq]; exact hy_cap,
      by dsimp only; rw [hu_eq, hbl_getD]; exact hkY_le,
      hnExp_lt, hnBlk_lt, htop_cap, ?_, ?_, ?_, ?_⟩
    · intro v hv
      dsimp only at hv
      rw [hu_eq, hbl_getD] at hv
      have htake : (flatRow d.ro.bagFlat d.ro.B yIdx).take (d.AT.bag d.y).card = (d.AT.bag d.y).sort (· ≤ ·) := by
        rw [hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d.y, encodeBagRow,
          List.take_append_of_le_length (by rw [Finset.length_sort])]
        rw [show (d.AT.bag d.y).card = ((d.AT.bag d.y).sort (· ≤ ·)).length from (Finset.length_sort _).symm,
          List.take_length]
      rw [htake] at hv
      rw [hV.2.2.2.2.2.2.2.1]
      exact hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d.y v ((Finset.mem_sort _).mp hv)
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hi' : i < d.ro.n := by rw [← hV.2.2.2.2.2.2.2.1]; exact hi
      have := hV.2.2.2.2.2.2.2.2.1 i hi'
      rw [List.getD_eq_getElem _ _ hi] at this
      split_ifs at this <;> simp [this]
    · intro b hb
      dsimp only at hb
      rw [hu_eq, hbl_getD] at hb
      rw [hprof'_row] at hb
      exact encodeBoolMat_mem_zero_one _ _ b hb
    · dsimp only
      rw [hV.2.2.2.2.2.2.2.1]
      have hB_le_M : d.ro.B ≤ d.ro.M_cl := by unfold RefDfsROData.B RefDfsROData.M_cl clMaxVerts; wr_omega
      have hB2_le_M2 : d.ro.B * d.ro.B ≤ d.ro.M_cl * d.ro.M_cl := Nat.mul_le_mul hB_le_M hB_le_M
      have hScl_pos : 1 ≤ d.ro.S_cl := by have := clStateRowWords_ge_two d.ro.c d.ro.ell; unfold RefDfsROData.S_cl; wr_omega
      have hcap_le_capS : d.ro.cap ≤ d.ro.cap * d.ro.S_cl := Nat.le_mul_of_pos_right d.ro.cap hScl_pos
      wr_omega
  sep_step from (⟨d.ro.cap, d.ro.B, d.ro.leftList, d.ro.rightList, d.ro.blList,
    d.ro.bagFlat, d.ro.inX, prof', d.st.dfs⟩ : CqDfsStepIn)
  sep_apply hUnusedStep.symm
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  have hC_chk : d.ro.B * (d.ro.B + 1) + 1 ≤ refComputeProfCost d.ro.c d.ro.ell := by
    unfold refComputeProfCost; dsimp only
    have h1 : d.ro.B * (d.ro.B + 1) ≤ d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) :=
      Nat.mul_le_mul_left d.ro.B (by have : d.ro.B ≤ d.ro.B * (d.ro.B + 1) := Nat.le_mul_of_pos_right _ (by dsimp only [RefDfsROData.B]; wr_omega); wr_omega)
    dsimp only [RefDfsROData.B] at h1 ⊢; wr_omega
  have hCpos : 1 ≤ refComputeProfCost d.ro.c d.ro.ell := by unfold refComputeProfCost; dsimp only; wr_omega
  have htot : Kcp * refComputeProfCost d.ro.c d.ro.ell + (Kchk * (d.ro.B * (d.ro.B + 1) + 1) + 220) + 110 ≤
      (Kcp + Kchk + 340) * refComputeProfCost d.ro.c d.ro.ell := by
    have m2 := Nat.mul_le_mul_left Kchk hC_chk
    have hs : (Kcp + Kchk + 340) * refComputeProfCost d.ro.c d.ro.ell =
      Kcp * refComputeProfCost d.ro.c d.ro.ell + Kchk * refComputeProfCost d.ro.c d.ro.ell +
      340 * refComputeProfCost d.ro.c d.ro.ell := by ring
    wr_omega
  sep_step -- return 0

structure RefLazyDFSIn (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph ℕ
  VG : Finset ℕ
  X : Finset ℕ
  AT : AnnotatedTD V
  hAT : AT.IsAnnotatedTD G VG
  Tpref : Finset V
  hpref : AT.tree.IsPrefix Tpref
  repMap : V → ClosureState
  nid : V → ℕ
  qsOf : V → List (ℕ × FinGraph)
  ro : RefDfsROData
  addrs : RefDfsAddrs
  maxSteps : ℕ
  st0 : RefLazyDfsState
  Inv : RefLazyDfsState → ℕ → Prop

def refLazyProfileDFSSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefLazyDFSIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes, pScr] ∧
        1 < 2 ^ ws ∧ pRes + 3 < 2 ^ ws ∧
        d.Inv d.st0 d.maxSteps ∧
        (∀ st rem, 0 < st.dfs.top → d.Inv st rem →
          0 < rem ∧
          ∃ x y : V,
            RefLazyDfsStepPre ws ⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.hpref, d.repMap, d.nid, d.qsOf, d.ro, d.addrs, st, x, y⟩ ∧
            d.Inv (refLazyDfsStepModel d.X d.AT d.hAT d.nid d.ro x y st) (rem - 1))⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat d.st0.profFlat *
      Assn.list pStack d.st0.dfs.stack * Assn.list pExp d.st0.dfs.explored *
      Assn.list pBlk d.st0.dfs.blocks * Assn.block pRes 3 * Assn.block pScr (2 * d.ro.B)
  post := fun d args nExpOut =>
    ⨆ (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ) (stF : RefLazyDfsState),
      ⌜args = [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes, pScr] ∧
        stF.dfs.top = 0 ∧ nExpOut = stF.dfs.nExp ∧ (∃ rem, d.Inv stF rem)⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat stF.profFlat *
      Assn.list pStack stF.dfs.stack * Assn.list pExp stF.dfs.explored *
      Assn.list pBlk stF.dfs.blocks * Assn.block pRes 3 * Assn.block pScr (2 * d.ro.B)

theorem refLazyProfileDFS_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f stepP : ℕ} {Kstep : ℕ}
    (hf : prog.procs[f]? = some (refLazyProfileDFS stepP))
    (hstep : Meets ws prog stepP ((refLazyDfsStepSpec (V := V) ws).withCost fun d _ =>
      Kstep * refComputeProfCost d.ro.c d.ro.ell)) :
    Meets ws prog f ((refLazyProfileDFSSpec (V := V) ws).withCost fun d _ =>
      d.maxSteps * (Kstep * refComputeProfCost d.ro.c d.ro.ell + 50) + 40) := by
  sep_enter d with h1_ws hpRes_ws hinv0 hnext
  sep_apply (block_three_split_dfs pRes)
  sep_words
  wr_set stepC := Kstep * refComputeProfCost d.ro.c d.ro.ell + 50 with hsc_def
  sep_step -- top := top0
  sep_step -- nExp := nExp0
  sep_step -- nBlk := nBlk0
  sep_while (fun s : RefLazyDfsState × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes, pScr,
        s.1.dfs.top, s.1.dfs.nExp, s.1.dfs.nBlk, s.2.2.1],
      d.Inv s.1 s.2.1,
      s.2.1 * stepC + 12,
      [RefDfsROHeap pCfg d.addrs d.ro, Assn.list d.addrs.pProfFlat s.1.profFlat,
       Assn.list pStack s.1.dfs.stack, Assn.list pExp s.1.dfs.explored,
       Assn.list pBlk s.1.dfs.blocks, Assn.list pRes [s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2],
       Assn.block pScr (2 * d.ro.B)]⟩ : SInv))
    (fun s => s.2.1)
    from (d.st0, d.maxSteps, 0, a, b, c) with ⟨st, rem, r0, ra, rb, rc⟩
  · obtain ⟨hrem_pos, x, y, hspre, hinv'⟩ := hnext st rem hcond hinv
    have hrem_split : (rem : ℤ) * (stepC : ℤ) = ((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
      have h1 : rem = (rem - 1) + 1 := by wr_omega
      calc (rem : ℤ) * (stepC : ℤ) = (((rem - 1) + 1 : ℕ) : ℤ) * (stepC : ℤ) := by rw [← h1]
        _ = ((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hpRes_1 : pRes + 1 < 2 ^ ws := by wr_omega
    have hpRes_2 : pRes + 2 < 2 ^ ws := by wr_omega
    sep_apply (Assn.list_le_block (a := pRes) (l := [ra, rb, rc]) (n := 3) rfl)
    sep_step from (⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.hpref, d.repMap, d.nid, d.qsOf, d.ro, d.addrs,
      st, x, y⟩ : RefLazyDfsStepIn V)
    wr_set st' := refLazyDfsStepModel d.X d.AT d.hAT d.nid d.ro x y st
    sep_step; (try subst top_1); (try subst top)
    sep_step; (try subst nExp_1); (try subst nExp)
    sep_step; (try subst nBlk)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (st', rem - 1, _r, st'.dfs.top, st'.dfs.nExp, st'.dfs.nBlk)) le_rfl)
    have hcr : ((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12 ≤
        (rem : ℤ) * (stepC : ℤ) + 12 - 4 - ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26 := by
      rw [hrem_split, hsc_def]; push_cast; wr_omega
    have hlt : rem - 1 < rem := by wr_omega
    have h1 : ($ ((rem : ℤ) * (stepC : ℤ) + 12 - 4 - ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26) : Assn) ≤
        ($ (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) : Assn) * Assn.gc := by
      rw [show ((rem : ℤ) * (stepC : ℤ) + 12 - 4 - ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26) =
          (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) +
            (((rem : ℤ) * (stepC : ℤ) + 12 - 4 - ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26) -
              (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12)) by ring]
      rw [Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
    calc _ ≤ ($ (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) * Assn.gc) * _ := Assn.mul_le_mul_of_le h1 le_rfl
      _ = (⌜rem - 1 < rem⌝ * (⌜argRegs [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes, pScr,
            st'.dfs.top, st'.dfs.nExp, st'.dfs.nBlk, _r] =
            argRegs [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes, pScr,
            st'.dfs.top, st'.dfs.nExp, st'.dfs.nBlk, _r] ∧ d.Inv st' (rem - 1)⌝ *
            $ (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) * _)) * Assn.gc := by
          simp only [hlt, hinv', true_and, Assn.pure_true, one_mul]; ac_rfl
  · have htop0 : st.dfs.top = 0 := by wr_omega
    have hex_rem : ∃ r, d.Inv st r := ⟨rem, hinv⟩
    sep_apply (Assn.list_le_block (a := pRes) (l := [ra, rb, rc]) (n := 3) rfl)
    sep_step -- return nExp

/-- Deterministic Word-RAM module for lazy Step 2 profile computation and blockage DFS
(`[Dyn2023, Lemma 4.23, Step 2]`). -/
def refineDfsMod : WordRAM.Module String :=
  ⟨[("refZeroDiag", fun _ => refZeroDiag),
    ("refOrChildFind", fun i => refOrChildFind (i "cqFindLocalTorso")),
    ("refOrChildOr", fun i => refOrChildOr (i "refOrSubAdj")),
    ("refOrChildApply", fun i => refOrChildApply (i "refOrChildFind") (i "refOrChildOr")),
    ("refOrChildTorso", fun i => refOrChildTorso (i "tdAdhesion") (i "refOrChildApply")),
    ("refOrOptChild", fun i => refOrOptChild (i "refOrChildTorso")),
    ("refProfCopyEdges", fun i => refProfCopyEdges (i "refCopyStrideMat")),
    ("refProfOrParentInner", fun i => refProfOrParentInner (i "tdAdhesion") (i "refOrSubAdj")),
    ("refProfOrParent", fun i => refProfOrParent (i "refProfOrParentInner")),
    ("refProfInitParent", fun i => refProfInitParent (i "refProfCopyEdges") (i "refProfOrParent")),
    ("refProfChildrenFw", fun i => refProfChildrenFw (i "refOrOptChild") (i "refZeroDiag")
       (i "cqFilterInX") (i "clFwAll")),
    ("refComputeNodeProf", fun i => refComputeNodeProf (i "refProfInitParent") (i "refProfChildrenFw")),
    ("refLazyDfsStep", fun i => refLazyDfsStep (i "refComputeNodeProf") (i "cqProfileDfsStep")),
    ("refLazyProfileDFS", fun i => refLazyProfileDFS (i "refLazyDfsStep"))]⟩

theorem refineDfsMod_noRand : refineDfsMod.NoRand := by
  intro q hq idx
  simp only [refineDfsMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold refZeroDiag; wram_no_rand
  · unfold refOrChildFind; wram_no_rand
  · unfold refOrChildOr; wram_no_rand
  · unfold refOrChildApply; wram_no_rand
  · unfold refOrChildTorso; wram_no_rand
  · unfold refOrOptChild; wram_no_rand
  · unfold refProfCopyEdges; wram_no_rand
  · unfold refProfOrParentInner; wram_no_rand
  · unfold refProfOrParent; wram_no_rand
  · unfold refProfInitParent; wram_no_rand
  · unfold refProfChildrenFw; wram_no_rand
  · unfold refComputeNodeProf; wram_no_rand
  · unfold refLazyDfsStep; wram_no_rand
  · unfold refLazyProfileDFS; wram_no_rand

universe u

private theorem refineDfsMod_meetsO_of (Kf Ko Ka Kc Kfl Kfw Kchk : ℕ)
    {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (hpdfs : profileDfsMod.Placed prog idx)
    (href : refineDfsMod.Placed prog idx)
    (hfw' : Meets ws prog (idx "clFwAll")
      ((clFwAllSpec ws).withCost fun (_, vList, A) _ =>
        Kfw * (vList.length * (vList.length * (vList.length + 1) + A.card + 1) + 1)))
    (hadh' : Meets ws prog (idx "tdAdhesion")
      ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Ka * (B + 1)))
    (hfl' : Meets ws prog (idx "cqFindLocalTorso")
      ((cqFindLocalTorsoSpec ws).withCost fun (c, ell, adh, qs, _) _ =>
        Kf * (qs.length * (clMaxVerts c ell * (adh.card + 1) + 1) + 1)))
    (hfil' : Meets ws prog (idx "cqFilterInX")
      ((cqFilterInXSpec ws).withCost fun (bs, _, _) _ => Kfl * (bs.length + 1)))
    (hchk' : Meets ws prog (idx "cqCheckBlockage")
      ((cqCheckBlockageSpec ws).withCost fun (bs, _, _) _ =>
        Kchk * (bs.length * (bs.length + 1) + 1)))
    (hcpMat' : Meets ws prog (idx "refCopyStrideMat")
      ((refCopyStrideMatSpec ws).withCost fun (_, k, _) _ => Kc * (k * (k + 1) + 1)))
    (horSub' : Meets ws prog (idx "refOrSubAdj")
      ((refOrSubAdjSpec ws).withCost fun d _ =>
        Ko * (d.sub.length * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 1))) :
    let K : ℕ := (Kc + Ka + 3 * Ko + 270) +
      (2 * (Ka + (Kf + 60 + (Ko + 60) + 50) + 140 + 30) + Kfl + 2 * Kfw + 260) + 80 + Kchk + 340
    (∀ (V : Type u) [Fintype V] [DecidableEq V],
      Meets ws prog (idx "refLazyDfsStep") ((refLazyDfsStepSpec (V := V) ws).withCost
        fun d _ => K * refComputeProfCost d.ro.c d.ro.ell)) ∧
    (∀ (V : Type u) [Fintype V] [DecidableEq V],
      Meets ws prog (idx "refLazyProfileDFS") ((refLazyProfileDFSSpec (V := V) ws).withCost
        fun d _ => (K + 90) * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell + 1))) := by
  intro K
  have hpush := cqDfsPushChildren_meets (ws := ws)
    (hpdfs "cqDfsPushChildren" (fun _ => cqDfsPushChildren) (by first | mem_step | simp [profileDfsMod]))
  have hzd := refZeroDiag_meets (ws := ws)
    (href "refZeroDiag" (fun _ => refZeroDiag) (by first | mem_step | simp [refineDfsMod]))
  have hce := refProfCopyEdges_meets
    (href "refProfCopyEdges" (fun i => refProfCopyEdges (i "refCopyStrideMat")) (by first | mem_step | simp [refineDfsMod])) hcpMat'
  have horIn := refProfOrParentInner_meets
    (href "refProfOrParentInner" (fun i => refProfOrParentInner (i "tdAdhesion") (i "refOrSubAdj")) (by first | mem_step | simp [refineDfsMod]))
    hadh' horSub'
  have horP := refProfOrParent_meets
    (href "refProfOrParent" (fun i => refProfOrParent (i "refProfOrParentInner")) (by first | mem_step | simp [refineDfsMod])) horIn
  have hstepCore := cqProfileDfsStep_meets (Tchk := fun n => Kchk * (n * (n + 1) + 1))
    (hpdfs "cqProfileDfsStep" (fun i => cqProfileDfsStep (i "cqCheckBlockage") (i "cqDfsPushChildren"))
      (by first | mem_step | simp [profileDfsMod]))
    hchk' (fun a b h => Nat.mul_le_mul_left Kchk (by wr_nlinarith)) hpush
  have mkStep : ∀ (V : Type u) [Fintype V] [DecidableEq V],
      Meets ws prog (idx "refLazyDfsStep")
        ((refLazyDfsStepSpec (V := V) ws).withCost fun d _ =>
          K * refComputeProfCost d.ro.c d.ro.ell) := by
    intro V _ _
    have hfind := refOrChildFind_meets (V := V)
      (href "refOrChildFind" (fun i => refOrChildFind (i "cqFindLocalTorso")) (by first | mem_step | simp [refineDfsMod])) hfl'
    have hor := refOrChildOr_meets (V := V)
      (href "refOrChildOr" (fun i => refOrChildOr (i "refOrSubAdj")) (by first | mem_step | simp [refineDfsMod])) horSub'
    have happ := refOrChildApply_meets (V := V)
      (href "refOrChildApply" (fun i => refOrChildApply (i "refOrChildFind") (i "refOrChildOr")) (by first | mem_step | simp [refineDfsMod]))
      hfind hor
    have hch := refOrChildTorso_meets (V := V)
      (href "refOrChildTorso" (fun i => refOrChildTorso (i "tdAdhesion") (i "refOrChildApply")) (by first | mem_step | simp [refineDfsMod]))
      hadh' happ
    have hopt := refOrOptChild_meets (V := V)
      (href "refOrOptChild" (fun i => refOrOptChild (i "refOrChildTorso")) (by first | mem_step | simp [refineDfsMod])) hch
    have hopt' : Meets ws prog (idx "refOrOptChild") ((refOrOptChildSpec (V := V) ws).withCost fun (d, _, _) _ =>
        (Ka + (Kf + 60 + (Ko + 60) + 50) + 140 + 30) * refOrChildCost d.ro.c d.ro.ell) :=
      hopt.withCost_mono fun (d, _, _) _ => by
        dsimp only
        have hpos : 1 ≤ refOrChildCost d.ro.c d.ro.ell := by unfold refOrChildCost; dsimp only; wr_omega
        have h30 : 30 ≤ 30 * refOrChildCost d.ro.c d.ro.ell := by wr_nlinarith
        have : (Ka + (Kf + 60 + (Ko + 60) + 50) + 140 + 30) * refOrChildCost d.ro.c d.ro.ell =
            (Ka + (Kf + 60 + (Ko + 60) + 50) + 140) * refOrChildCost d.ro.c d.ro.ell +
            30 * refOrChildCost d.ro.c d.ro.ell := by ring
        wr_omega
    have hinitP := refProfInitParent_meets (V := V)
      (href "refProfInitParent" (fun i => refProfInitParent (i "refProfCopyEdges") (i "refProfOrParent")) (by first | mem_step | simp [refineDfsMod]))
      hce horP
    have hchFw := refProfChildrenFw_meets (V := V)
      (href "refProfChildrenFw" (fun i => refProfChildrenFw (i "refOrOptChild") (i "refZeroDiag")
        (i "cqFilterInX") (i "clFwAll")) (by first | mem_step | simp [refineDfsMod])) hopt' hzd hfil' hfw'
    have hcomp := refComputeNodeProf_meets (V := V)
      (href "refComputeNodeProf" (fun i => refComputeNodeProf (i "refProfInitParent") (i "refProfChildrenFw")) (by first | mem_step | simp [refineDfsMod]))
      hinitP hchFw
    exact refLazyDfsStep_meets (V := V)
      (href "refLazyDfsStep" (fun i => refLazyDfsStep (i "refComputeNodeProf") (i "cqProfileDfsStep"))
        (by first | mem_step | simp [refineDfsMod])) hcomp hstepCore
  refine ⟨mkStep, fun V _ _ => ?_⟩
  have hdfs := refLazyProfileDFS_meets (V := V)
    (href "refLazyProfileDFS" (fun i => refLazyProfileDFS (i "refLazyDfsStep")) (by first | mem_step | simp [refineDfsMod]))
    (mkStep V)
  refine hdfs.withCost_mono fun d _ => ?_
  have hpos : 1 ≤ refComputeProfCost d.ro.c d.ro.ell := by unfold refComputeProfCost; dsimp only; wr_omega
  have hmul : d.maxSteps * (K * refComputeProfCost d.ro.c d.ro.ell + 50) + 40 ≤
      (K + 90) * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell + 1) := by
    have h1 : d.maxSteps * (K * refComputeProfCost d.ro.c d.ro.ell + 50) ≤
        d.maxSteps * ((K + 50) * refComputeProfCost d.ro.c d.ro.ell) :=
      Nat.mul_le_mul_left d.maxSteps (by wr_nlinarith)
    have h2 : d.maxSteps * ((K + 50) * refComputeProfCost d.ro.c d.ro.ell) =
        (K + 50) * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell) := by ring
    wr_nlinarith
  exact hmul

/-- Combined uniform-constant verification bundle for `refineDfsMod`:
lazy top-down blockage DFS step (`refLazyDfsStep`) and driver (`refLazyProfileDFS`). -/
theorem refineDfsMod_meetsO :
    ∃ Kstep Kdfs : ℕ, ∀ {ws : ℕ} {evalName : String} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx →
      typSeqMod.Placed prog idx →
      clCoreMod.Placed prog idx →
      clTorsoMod.Placed prog idx →
      (prefixDataMod evalName).Placed prog idx →
      blockageMod.Placed prog idx →
      profileDfsMod.Placed prog idx →
      refineDfsHelpMod.Placed prog idx →
      refineDfsMod.Placed prog idx →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "refLazyDfsStep") ((refLazyDfsStepSpec (V := V) ws).withCost
          fun d _ => Kstep * refComputeProfCost d.ro.c d.ro.ell)) ∧
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "refLazyProfileDFS") ((refLazyProfileDFSSpec (V := V) ws).withCost
          fun d _ => Kdfs * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell + 1))) := by
  let Kidx : ℕ := 30
  let Kf : ℕ := Kidx + 230
  let Ko : ℕ := 2 * Kidx + 200
  let Ka : ℕ := 2 * 80 + 60
  let Kc : ℕ := 90
  let Kfl : ℕ := 60
  let Kchk : ℕ := 60 + 140
  let K : ℕ := (Kc + Ka + 3 * Ko + 270) +
    (2 * (Ka + (Kf + 60 + (Ko + 60) + 50) + 140 + 30) + Kfl + 2 * kClFwAll + 260) + 80 + Kchk + 340
  refine ⟨K, K + 90, fun {ws evalName prog idx} ha ht hcl hcto hpd hblk hpdfs hhelp href => ?_⟩
  have hfw' := (clTorsoMod_meets_unif (ws := ws) ha ht hcl hcto).2.1
  have hinter' : Meets ws prog (idx "tdSortedInter")
      ((tdSortedInterSpec ws).withCost fun (as, bs, _) _ => 80 * (as.length + bs.length + 1)) :=
    (tdSortedInter_meets
      (hpd "tdSortedInter" (fun _ => tdSortedInter) (by first | mem_step | simp [prefixDataMod]))).withCost_mono
      fun (as, bs, _) _ => by dsimp only; wr_omega
  have hadh' : Meets ws prog (idx "tdAdhesion")
      ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Ka * (B + 1)) :=
    (tdAdhesion_meets (Tinter := fun a b => 80 * (a + b + 1))
      (hpd "tdAdhesion" (fun i => tdAdhesion (i "tdSortedInter")) (by first | mem_step | simp [prefixDataMod]))
      hinter' (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left 80 (by wr_omega))).withCost_mono
      fun (_, B, _, _, _, _, _, _) _ => by dsimp only [Ka]; wr_omega
  have hidx' : Meets ws prog (idx "clIdxOf")
      ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1)) :=
    (clIdxOf_meets (hcl "clIdxOf" (fun _ => clIdxOf) (by first | mem_step | simp [clCoreMod]))).withCost_mono
      fun (xs, _) _ => by dsimp only [Kidx]; wr_omega
  have hchkV' : Meets ws prog (idx "cqCheckVertsInX")
      ((cqCheckVertsInXSpec ws).withCost fun (vs, _, adhList) _ =>
        (Kidx + 100) * (vs.length * (adhList.length + 1) + 1)) :=
    (cqCheckVertsInX_meets (Tidx := fun l => Kidx * (l + 1))
      (hblk "cqCheckVertsInX" (fun i => cqCheckVertsInX (i "clIdxOf")) (by first | mem_step | simp [blockageMod]))
      hidx').withCost_mono fun (vs, _, adhList) _ => by
      dsimp only
      have h1 : Kidx * (adhList.length + 1) + 70 ≤ (Kidx + 70) * (adhList.length + 1) := by
        wr_nlinarith
      have h2 : vs.length * (Kidx * (adhList.length + 1) + 70) ≤
          (Kidx + 70) * (vs.length * (adhList.length + 1)) := by
        calc vs.length * _ ≤ vs.length * ((Kidx + 70) * (adhList.length + 1)) :=
              Nat.mul_le_mul_left _ h1
          _ = (Kidx + 70) * (vs.length * (adhList.length + 1)) := by ring
      wr_nlinarith
  have hfl' : Meets ws prog (idx "cqFindLocalTorso")
      ((cqFindLocalTorsoSpec ws).withCost fun (c, ell, adh, qs, _) _ =>
        Kf * (qs.length * (clMaxVerts c ell * (adh.card + 1) + 1) + 1)) :=
    (cqFindLocalTorso_meets (Tchk := fun a b => (Kidx + 100) * (a * (b + 1) + 1))
      (hblk "cqFindLocalTorso" (fun i => cqFindLocalTorso (i "cqCheckVertsInX"))
        (by first | mem_step | simp [blockageMod]))
      hchkV' (fun _ _ _ h => Nat.mul_le_mul_left (Kidx + 100) (by wr_nlinarith))).withCost_mono
      fun (c, ell, adh, qs, _) _ => by
      dsimp only [Kf]
      wr_set U := clMaxVerts c ell * (adh.card + 1) + 1
      have hU : 1 ≤ U := by wr_omega
      have h1 : (Kidx + 100) * U + 90 ≤ (Kidx + 190) * U := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left qs.length h1
      wr_nlinarith
  have hfil' : Meets ws prog (idx "cqFilterInX")
      ((cqFilterInXSpec ws).withCost fun (bs, _, _) _ => Kfl * (bs.length + 1)) :=
    (cqFilterInX_meets
      (hblk "cqFilterInX" (fun _ => cqFilterInX) (by first | mem_step | simp [blockageMod]))).withCost_mono
      fun (bs, _, _) _ => by dsimp only [Kfl]; wr_omega
  have hrow' : Meets ws prog (idx "cqRowAllAdj")
      ((cqRowAllAdjSpec ws).withCost fun (kB, _, _) _ => 60 * (kB + 1)) :=
    (cqRowAllAdj_meets
      (hblk "cqRowAllAdj" (fun _ => cqRowAllAdj) (by first | mem_step | simp [blockageMod]))).withCost_mono
      fun (kB, _, _) _ => by dsimp only; wr_omega
  have hchk' : Meets ws prog (idx "cqCheckBlockage")
      ((cqCheckBlockageSpec ws).withCost fun (bs, _, _) _ =>
        Kchk * (bs.length * (bs.length + 1) + 1)) :=
    (cqCheckBlockage_meets (Trow := fun kB => 60 * (kB + 1))
      (hblk "cqCheckBlockage" (fun i => cqCheckBlockage (i "cqRowAllAdj"))
        (by first | mem_step | simp [blockageMod]))
      hrow').withCost_mono fun (bs, _, _) _ => by
      dsimp only [Kchk]
      have h1 : 60 * (bs.length + 1) + 90 ≤ 150 * (bs.length + 1) := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left bs.length h1
      wr_nlinarith
  have hcrow' : Meets ws prog (idx "refCopyStrideRow")
      ((refCopyStrideRowSpec ws).withCost fun d _ => 45 * (d.k + 1)) :=
    (refCopyStrideRow_meets (ws := ws)
      (hhelp "refCopyStrideRow" (fun _ => refCopyStrideRow)
        (by first | mem_step | simp [refineDfsHelpMod]))).withCost_mono fun d _ => by wr_omega
  have hcpMat' : Meets ws prog (idx "refCopyStrideMat")
      ((refCopyStrideMatSpec ws).withCost fun (_, k, _) _ => Kc * (k * (k + 1) + 1)) :=
    (refCopyStrideMat_meets
      (hhelp "refCopyStrideMat" (fun i => refCopyStrideMat (i "refCopyStrideRow"))
        (by first | mem_step | simp [refineDfsHelpMod]))
      hcrow').withCost_mono fun (_, k, _) _ => by dsimp only [Kc]; wr_nlinarith
  have horRow' : Meets ws prog (idx "refOrSubAdjRow")
      ((refOrSubAdjRowSpec ws).withCost fun d _ =>
        (2 * Kidx + 120) * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1))) :=
    (refOrSubAdjRow_meets
      (hhelp "refOrSubAdjRow" (fun i => refOrSubAdjRow (i "clIdxOf"))
        (by first | mem_step | simp [refineDfsHelpMod]))
      hidx').withCost_mono fun d _ => by
      wr_set L := d.srcV.length + d.dstV.length + 1
      have hL : 1 ≤ L := by wr_omega
      have h1 : Kidx * (d.srcV.length + d.dstV.length + 2) + 80 ≤ (2 * Kidx + 80) * L := by
        have := Nat.mul_le_mul_left Kidx (show d.srcV.length + d.dstV.length + 2 ≤ 2 * L by wr_omega)
        wr_nlinarith
      have h2 := Nat.mul_le_mul_left (d.sub.length + 1) h1
      have h4 : 40 ≤ 40 * ((d.sub.length + 1) * L) := Nat.le_mul_of_pos_right 40 (by wr_nlinarith)
      wr_nlinarith
  have horSub' : Meets ws prog (idx "refOrSubAdj")
      ((refOrSubAdjSpec ws).withCost fun d _ =>
        Ko * (d.sub.length * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 1)) :=
    (refOrSubAdj_meets
      (hhelp "refOrSubAdj" (fun i => refOrSubAdj (i "refOrSubAdjRow"))
        (by first | mem_step | simp [refineDfsHelpMod]))
      horRow').withCost_mono fun d _ => by
      dsimp only [Ko]
      wr_set U := (d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)
      have hU : 1 ≤ U := by dsimp only [U]; wr_nlinarith
      have h1 : (2 * Kidx + 120) * U + 45 ≤ (2 * Kidx + 165) * U := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.sub.length h1
      change d.sub.length * ((2 * Kidx + 120) * U + 45) + 35 ≤
        (2 * Kidx + 200) * (d.sub.length * U + 1)
      wr_nlinarith
  exact refineDfsMod_meetsO_of Kf Ko Ka Kc Kfl kClFwAll Kchk hpdfs href
    hfw' hadh' hfl' hfil' hchk' hcpMat' horSub'

end RefLazyDFS

end MinorDecomp.Dyn
