module

public import MinorDecomp.Dyn.WramDynInitMath
public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Dyn.WramRefineDriverCfg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Parameter and Scratch-Size Calculators for `dynInit`

Provides deterministic, parameter-free Word-RAM procedures that compute the scalar parameters and
scratch-size factors needed by `dynInit`:
* `dynFindSeqLen`: overflow-safe computation of `heightSeqLen c N` in `O(heightSeqLen c N + 1)` time.
* `dynComputePotConst`: computes `leanRefinePotConst M k cCl` in `O_{M, k}(1)` time.
* `dynComputeShrinkScr`: computes `dynShrinkScrWords M k n` in `O(1)` time.
* `dynComputeRefScrFac`: computes `refRefineScrFactor M k` in `O_{M, k}(1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Overflow-Safe `dynFindSeqLen` -/

section ScalarHelpers

/-- Overflow-safe computation of `heightSeqLen c N` (`2 ≤ c`, `2 ≤ N`): tests `(N - 1) / c < hCur`
and `(N - 1) / hNext < nCur` before multiplying so every intermediate stays strictly below `N`. -/
wram_def dynFindSeqLen (c, nLim) {
  a := 1
  nCur := 1
  hCur := 1
  done := 0
  while done == 0 {
    q1 := (nLim - 1) / c
    if q1 < hCur {
      done := 1
    } else {
      hNext := hCur * c
      q2 := (nLim - 1) / hNext
      if q2 < nCur {
        done := 1
      } else {
        nCur := nCur * hNext
        hCur := hNext
        a := a + 1
      }
    }
  }
  return a
}

def dynFindSeqLenSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (c, N) args =>
    ⌜args = [c, N] ∧ 2 ≤ c ∧ 2 ≤ N ∧ c + N + 16 < 2 ^ ws⌝
  post := fun (c, N) args o =>
    ⌜args = [c, N] ∧ o = heightSeqLen c N⌝

private lemma div_lt_iff_le_mul {a b N : ℕ} (hb : 0 < b) (hN : 1 ≤ N) :
    (N - 1) / b < a ↔ N ≤ a * b := by
  constructor
  · intro h
    have h1 : (N - 1) / b + 1 ≤ a := h
    have h2 : N - 1 < ((N - 1) / b + 1) * b := by
      have := Nat.div_add_mod (N - 1) b
      have := Nat.mod_lt (N - 1) hb
      rw [Nat.add_mul, Nat.one_mul]; wr_nlinarith
    have h3 : ((N - 1) / b + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    wr_omega
  · intro h
    by_contra hge
    have ha : a ≤ (N - 1) / b := Nat.le_of_not_lt hge
    have h1 : a * b ≤ (N - 1) / b * b := Nat.mul_le_mul_right b ha
    have h2 : (N - 1) / b * b ≤ N - 1 := Nat.div_mul_le_self (N - 1) b
    wr_omega

private lemma heightSeqLen_eq_of_bounds {c N a : ℕ} (hc : 2 ≤ c) (ha : 1 ≤ a)
    (hreach : N ≤ c ^ triNum a) (hbelow : ∀ j, 1 ≤ j → j < a → c ^ triNum j < N) :
    a = heightSeqLen c N := by
  obtain ⟨h1, h2, hmin⟩ := heightSeqLen_spec (c := c) (N := N) hc
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hmin a ha hlt
    wr_omega
  · have := hbelow (heightSeqLen c N) h1 hgt
    wr_omega

private lemma triNum_succ_eq (a : ℕ) : triNum (a + 1) = triNum a + (a + 1) := by
  unfold triNum
  have h1 : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

set_option maxHeartbeats 800000 in
theorem dynFindSeqLen_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynFindSeqLen) :
    Meets ws prog f ((dynFindSeqLenSpec ws).withCost fun (c, N) _ => 60 * heightSeqLen c N + 60) := by
  sep_enter ⟨c, N⟩ with hc hN hws
  sep_words
  wr_set aStar := heightSeqLen c N
  obtain ⟨haStar_pos, haStar_ge, haStar_min⟩ := heightSeqLen_spec (c := c) (N := N) hc
  have htri_lt : ∀ a, 1 ≤ a → a ≤ aStar → c ^ triNum (a - 1) < N := by
    intro a ha1 hale
    by_cases ha : a = 1
    · subst ha; simp [triNum]; wr_omega
    · exact haStar_min (a - 1) (by wr_omega) (by wr_omega)
  have hpow_lt : ∀ a, 1 ≤ a → a ≤ aStar → c ^ (a - 1) < N := by
    intro a ha1 hale
    have hle : a - 1 ≤ triNum (a - 1) := by
      rcases Nat.eq_zero_or_pos (a - 1) with h0 | hp
      · rw [h0]; simp [triNum]
      · have h2 := two_mul_triNum (a - 1)
        have h1 : 2 * (a - 1) ≤ (a - 1) * (a - 1 + 1) := by wr_nlinarith
        wr_omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by wr_omega) hle) (htri_lt a ha1 hale)
  sep_step -- a := 1
  sep_step -- nCur := 1
  sep_step -- hCur := 1
  sep_step -- done := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    let a := st.1
    let done := st.2.1
    let q1 := st.2.2.1
    let hNext := st.2.2.2.1
    let q2 := st.2.2.2.2
    (⟨[c, N, a, c ^ triNum (a - 1), c ^ (a - 1), done, q1, hNext, q2],
      1 ≤ a ∧ a ≤ aStar ∧ done ≤ 1 ∧ (done = 1 → a = aStar),
      60 * (aStar - a + (1 - done)) + 15,
      []⟩ : SInv))
    (fun st => aStar - st.1 + (1 - st.2.1))
    from (1, 0, 0, 0, 0) with ⟨a, done, q1, hNext, q2⟩
  · have ha1 : 1 ≤ a := by wr_omega
    have hale : a ≤ aStar := by wr_omega
    have hdone0 : done = 0 := hcond
    subst hdone0
    have hnCur_lt : c ^ triNum (a - 1) < N := htri_lt a ha1 hale
    have hhCur_lt : c ^ (a - 1) < N := hpow_lt a ha1 hale
    have htri_a : triNum a = triNum (a - 1) + a := by
      have := triNum_succ_eq (a - 1); rwa [Nat.sub_add_cancel ha1] at this
    have hpow_a : c ^ (a - 1) * c = c ^ a := by
      calc c ^ (a - 1) * c = c ^ (a - 1 + 1) := (Nat.pow_succ c (a - 1)).symm
        _ = c ^ a := by rw [Nat.sub_add_cancel ha1]
    have hpow_tri_a : c ^ triNum (a - 1) * (c ^ (a - 1) * c) = c ^ triNum a := by
      rw [hpow_a, ← Nat.pow_add, ← htri_a]
    sep_step -- q1 := (nLim - 1) / c
    sep_step -- if q1 < hCur
    · have hlt_q1 : (N - 1) / c < c ^ (a - 1) := by rwa [← hq1_1]
      have hge_h : N ≤ c ^ (a - 1) * c := (div_lt_iff_le_mul (by wr_omega) (by wr_omega)).mp hlt_q1
      have hge_tri : N ≤ c ^ triNum a := by
        rw [← hpow_tri_a]
        exact le_trans hge_h (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by wr_omega)))
      have ha_eq : a = aStar := heightSeqLen_eq_of_bounds hc ha1 hge_tri fun j hj1 hja =>
        haStar_min j hj1 (by wr_omega)
      sep_step -- done := 1
    · have hnlt_q1 : ¬ ((N - 1) / c < c ^ (a - 1)) := by
        rw [← hq1_1]; exact not_lt.mpr hcond_1
      have hlt_h : c ^ (a - 1) * c < N := by
        have := mt (div_lt_iff_le_mul (by wr_omega) (by wr_omega)).mpr hnlt_q1
        wr_omega
      have hhNext_pos : 0 < c ^ (a - 1) * c := Nat.mul_pos (Nat.pow_pos (by wr_omega)) (by wr_omega)
      sep_step -- hNext := hCur * c
      sep_step -- q2 := (nLim - 1) / hNext
      sep_step -- if q2 < nCur
      · have hlt_q2 : (N - 1) / (c ^ (a - 1) * c) < c ^ triNum (a - 1) := by
          rwa [← hhNext_1, ← hq2_1]
        have hge_tri : N ≤ c ^ triNum a := by
          rw [← hpow_tri_a]
          exact (div_lt_iff_le_mul hhNext_pos (by wr_omega)).mp hlt_q2
        have ha_eq : a = aStar := heightSeqLen_eq_of_bounds hc ha1 hge_tri fun j hj1 hja =>
          haStar_min j hj1 (by wr_omega)
        sep_step -- done := 1
      · have hnlt_q2 : ¬ ((N - 1) / (c ^ (a - 1) * c) < c ^ triNum (a - 1)) := by
          rw [← hhNext_1, ← hq2_1]; exact not_lt.mpr hcond_2
        have hlt_tri : c ^ triNum a < N := by
          rw [← hpow_tri_a]
          have := mt (div_lt_iff_le_mul hhNext_pos (by wr_omega)).mpr hnlt_q2
          wr_omega
        have ha_lt : a < aStar := by
          have hge_N : N ≤ c ^ triNum aStar := haStar_ge
          by_contra hge
          have heq : a = aStar := by wr_omega
          subst heq; wr_omega
        have ha_ws : a + 1 < 2 ^ ws := by
          have h1 : a ≤ c ^ a := le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hc a)
          rw [← hpow_a] at h1; wr_omega
        sep_step -- nCur := nCur * hNext
        sep_step -- hCur := hNext
        have hstep_tri : c ^ triNum (a - 1) * (c ^ (a - 1) * c) = c ^ triNum (a + 1 - 1) := by
          simpa using hpow_tri_a
        have hstep_h : c ^ (a - 1) * c = c ^ (a + 1 - 1) := by
          simpa using hpow_a
        sep_step -- a := a + 1
  · have hdone1 : done = 1 := by wr_omega
    have ha_eq : a = aStar := by wr_omega
    subst ha_eq
    sep_step -- return a

end ScalarHelpers

/-! ## Section 2: Parameter and Scratch-Size Calculators -/

section ParamCalculators

/-- Computes `leanRefinePotConst M k cCl` in `O(k + log M + 1)` time. -/
wram_def dynComputePotConst (powP log2P : ℕ) (mFac, k, cCl) {
  vEllW := 18 * k + 17
  vPow2 := powP(2, vEllW + 2)
  vBigL := vPow2 + 1
  vMIf := powP(cCl + vEllW + 3, 2 * k + 2)
  vS := vEllW + 3 + 2 * cCl
  vLg1 := log2P(mFac * vS)
  vCHX := 48 * (vLg1 + 2) + vEllW + 52
  vLg2 := log2P(2 * vS + 2)
  vCHlog := 2 * (vLg2 + 4) + 6
  vGVal := powP(53 * (vEllW + 4), vEllW + 1)
  vT1 := 14 * mFac * vBigL * vS * (vCHX + vCHlog)
  vT2 := vMIf * vCHX
  vT3 := 52 * (vEllW + 4)
  return vGVal * (vT1 + vT2 + vT3)
}

def dynComputePotConstSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (M, k, cCl) args =>
    ⌜args = [M, k, cCl] ∧ 1 ≤ M ∧ leanRefinePotConst M k cCl + 64 < 2 ^ ws⌝
  post := fun (M, k, cCl) args o =>
    ⌜args = [M, k, cCl] ∧ o = leanRefinePotConst M k cCl⌝

set_option maxHeartbeats 1000000 in
theorem dynComputePotConst_meets {ws : ℕ} {prog : Program} {f powP log2P : ℕ}
    {Kpow Klog : ℕ}
    (hp : prog.procs[f]? = some (dynComputePotConst powP log2P))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1)))
    (hlog : Meets ws prog log2P ((dynLog2Spec ws).withCost fun x _ => Klog * (Nat.log 2 x + 1))) :
    Meets ws prog f ((dynComputePotConstSpec ws).withCost fun (M, k, cCl) _ =>
      Kpow * (2 * leanDynWidth k + 2 * k + 8) +
      Klog * (Nat.log 2 (M * (leanDynWidth k + 3 + 2 * cCl)) +
        Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * cCl) + 2) + 2) + 200) := by
  sep_enter ⟨M, k, cCl⟩ with hM hws
  sep_words
  wr_set ellW := leanDynWidth k with h_ellW
  have hellW : ellW = 18 * k + 17 := rfl
  wr_set bigL := 2 ^ (ellW + 2) + 1
  wr_set mIf := (cCl + ellW + 3) ^ (2 * k + 2)
  wr_set s := ellW + 3 + 2 * cCl with h_s
  wr_set lg1 := Nat.log 2 (M * s)
  wr_set cHX := 48 * (lg1 + 2) + ellW + 52
  wr_set lg2 := Nat.log 2 (2 * s + 2)
  wr_set cHlog := 2 * (lg2 + 4) + 6
  wr_set gVal := gFun ellW (ellW + 1)
  have hpot_eq : leanRefinePotConst M k cCl =
      gVal * (14 * M * bigL * s * (cHX + cHlog) + mIf * cHX + 52 * (ellW + 4)) := rfl
  have hgPos : 1 ≤ gVal := gFun_pos ellW (ellW + 1)
  have hbigLPos : 2 ≤ bigL := by
    have : 1 ≤ 2 ^ (ellW + 2) := Nat.one_le_pow _ _ (by decide); wr_omega
  have hcHXPos : 1 ≤ cHX := by wr_omega
  have hsPos : 3 ≤ s := by wr_omega
  have hinner_le : 14 * M * bigL * s * (cHX + cHlog) + mIf * cHX + 52 * (ellW + 4) ≤
      leanRefinePotConst M k cCl := by
    rw [hpot_eq]; exact Nat.le_mul_of_pos_left _ hgPos
  have hg_le : gVal ≤ leanRefinePotConst M k cCl := by
    rw [hpot_eq]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hMs_le : M * s ≤ 14 * M * bigL * s * (cHX + cHlog) := by
    have h1 : M * s ≤ 14 * M * s := by wr_nlinarith
    have h2 : 14 * M * s ≤ 14 * M * bigL * s := by wr_nlinarith
    have h3 : 14 * M * bigL * s ≤ 14 * M * bigL * s * (cHX + cHlog) :=
      Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have h2s2_le : 2 * s + 2 ≤ 14 * M * bigL * s * (cHX + cHlog) := by
    have : 2 * s + 2 ≤ 14 * s := by wr_omega
    have : 14 * s ≤ 14 * M * s := by
      rw [show 14 * M * s = M * (14 * s) by ring]; exact Nat.le_mul_of_pos_left _ hM
    have : 14 * M * s ≤ 14 * M * bigL * s := by
      rw [show 14 * M * bigL * s = bigL * (14 * M * s) by ring]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
    have : 14 * M * bigL * s ≤ 14 * M * bigL * s * (cHX + cHlog) :=
      Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hpow2_le : 2 ^ (ellW + 2) ≤ 14 * M * bigL * s * (cHX + cHlog) := by
    have h1 : 2 ^ (ellW + 2) ≤ bigL := by unfold bigL; wr_omega
    have h2 : bigL ≤ 14 * M * bigL := Nat.le_mul_of_pos_left _ (by wr_omega)
    have h3 : 14 * M * bigL ≤ 14 * M * bigL * s := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h4 : 14 * M * bigL * s ≤ 14 * M * bigL * s * (cHX + cHlog) :=
      Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hmIf_le : mIf ≤ mIf * cHX := Nat.le_mul_of_pos_right _ hcHXPos
  have hcHX_le : cHX ≤ mIf * cHX := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by wr_omega))
  have hcHsum_le : cHX + cHlog ≤ 14 * M * bigL * s * (cHX + cHlog) := by
    have hpos : 1 ≤ 14 * M * bigL * s := by
      have h1 : 1 ≤ 14 * M := by wr_omega
      have h2 : 1 ≤ 14 * M * bigL := Nat.mul_pos h1 (by wr_omega)
      exact Nat.mul_pos h2 (by wr_omega)
    exact Nat.le_mul_of_pos_left _ hpos
  have hcEl_le : cCl + ellW + 3 ≤ mIf := by
    have h1 : 1 ≤ cCl + ellW + 3 := by wr_omega
    calc cCl + ellW + 3 = (cCl + ellW + 3) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (cCl + ellW + 3) ^ (2 * k + 2) := Nat.pow_le_pow_right h1 (by wr_omega)
  have h53_le : 53 * (ellW + 4) ≤ gVal := by
    unfold gVal gFun
    calc 53 * (ellW + 4) = (53 * (ellW + 4)) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (53 * (ellW + 4)) ^ (ellW + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  wr_set pow2V := 2 ^ (ellW + 2)
  wr_set potV := leanRefinePotConst M k cCl with h_potV
  have hpow2V_def : 2 ^ (ellW + 2) = pow2V := rfl
  have hbigL_def : pow2V + 1 = bigL := rfl
  have hmIf_def : (cCl + ellW + 3) ^ (2 * k + 2) = mIf := rfl
  have hs_def : ellW + 3 + 2 * cCl = s := rfl
  have hlg1_def : Nat.log 2 (M * s) = lg1 := rfl
  have hcHX_def : 48 * (lg1 + 2) + ellW + 52 = cHX := rfl
  have hlg2_def : Nat.log 2 (2 * s + 2) = lg2 := rfl
  have hcHlog_def : 2 * (lg2 + 4) + 6 = cHlog := rfl
  have hgVal_def : (53 * (ellW + 4)) ^ (ellW + 1) = gVal := rfl
  have hpotV_eq : gVal * (14 * M * bigL * s * (cHX + cHlog) + mIf * cHX + 52 * (ellW + 4)) = potV :=
    hpot_eq.symm
  have hwsV : potV + 64 < 2 ^ ws := hws
  have hinner_leV : 14 * M * bigL * s * (cHX + cHlog) + mIf * cHX + 52 * (ellW + 4) ≤ potV := hinner_le
  have hg_leV : gVal ≤ potV := hg_le
  have hpow2V_le : pow2V ≤ 14 * M * bigL * s * (cHX + cHlog) := hpow2_le
  have ht1_1 : 14 * M ≤ 14 * M * bigL * s * (cHX + cHlog) := by
    have h1 : 14 * M ≤ 14 * M * bigL := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h2 : 14 * M * bigL ≤ 14 * M * bigL * s := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h3 : 14 * M * bigL * s ≤ 14 * M * bigL * s * (cHX + cHlog) := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have ht1_2 : 14 * M * bigL ≤ 14 * M * bigL * s * (cHX + cHlog) := by
    have h2 : 14 * M * bigL ≤ 14 * M * bigL * s := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h3 : 14 * M * bigL * s ≤ 14 * M * bigL * s * (cHX + cHlog) := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have ht1_3 : 14 * M * bigL * s ≤ 14 * M * bigL * s * (cHX + cHlog) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hkeep := RefKeep.intro (And.intro h_ellW
    (And.intro h_s
    (And.intro h_potV
    (And.intro hpow2V_def (And.intro hmIf_def (And.intro hgVal_def (And.intro hlg1_def hlg2_def)))))))
  clear hws hinner_le hg_le hpot_eq hpow2_le h_ellW h_s h_potV hpow2V_def hmIf_def hgVal_def hlg1_def hlg2_def
  clear_value ellW bigL mIf s lg1 cHX lg2 cHlog gVal pow2V potV
  sep_step -- vEllW
  rw [← hellW] at hvEllW; subst vEllW
  have hpow2_ws : 2 ^ (ellW + 2) + (ellW + 2) + 16 < 2 ^ ws := by
    rw [hkeep.get.2.2.2.1]; wr_omega
  sep_step from (2, ellW + 2) -- vPow2
  rw [hkeep.get.2.2.2.1] at hvPow2; subst vPow2
  sep_step -- vBigL
  rw [hbigL_def]
  have hmIf_ws : (cCl + ellW + 3) ^ (2 * k + 2) + (2 * k + 2) + 16 < 2 ^ ws := by
    rw [hkeep.get.2.2.2.2.1]; wr_omega
  sep_step from (cCl + ellW + 3, 2 * k + 2) -- vMIf
  rw [hkeep.get.2.2.2.2.1] at hvMIf; subst vMIf
  sep_step -- vS
  rw [hs_def] at hvS; subst vS
  sep_step from (M * s) -- vLg1
  rw [hkeep.get.2.2.2.2.2.2.1] at hvLg1; subst vLg1
  sep_step -- vCHX
  rw [hcHX_def] at hvCHX; subst vCHX
  sep_step from (2 * s + 2) -- vLg2
  rw [hkeep.get.2.2.2.2.2.2.2] at hvLg2; subst vLg2
  sep_step -- vCHlog
  rw [hcHlog_def] at hvCHlog; subst vCHlog
  have hg_ws : (53 * (ellW + 4)) ^ (ellW + 1) + (ellW + 1) + 16 < 2 ^ ws := by
    rw [hkeep.get.2.2.2.2.2.1]
    have h2g : 2 * gVal ≤ potV := by
      rw [← hpotV_eq, Nat.mul_comm 2 gVal]
      exact Nat.mul_le_mul_left gVal (by wr_omega)
    wr_omega
  sep_step from (53 * (ellW + 4), ellW + 1) -- vGVal
  rw [hkeep.get.2.2.2.2.2.1] at hvGVal; subst vGVal
  sep_step -- vT1
  subst vT1
  sep_step -- vT2
  sep_step -- vT3
  subst vT3
  have hret_ws : gVal * (14 * M * bigL * s * (cHX + cHlog) + mIf * cHX + 52 * (ellW + 4)) < 2 ^ ws := by
    rw [hpotV_eq]; wr_omega
  have hret_eq : gVal * (14 * M * bigL * s * (cHX + cHlog) + mIf * cHX + 52 * (ellW + 4)) =
      leanRefinePotConst M k cCl := by
    rw [hpotV_eq, hkeep.get.2.2.1]
  sep_step -- return
  obtain ⟨h_ellW, h_s, _, _, _, _, h_lg1, h_lg2⟩ := hkeep.get
  rw [← h_lg1, ← h_lg2, h_s, h_ellW]
  push_cast; wr_linarith

/-- Computes `dynShrinkScrWords M k n` in `O(1)` time from `(M, k, n, cCl, ell, B, cap)`. -/
wram_def dynComputeShrinkScr (mFac, k, n, cCl, ell, bCap, cap) {
  bLean := mFac * (n + 1)
  b0 := 3 * k + 3
  leanNeed := 8 + (8 + (bLean + (3 * bLean) * (b0 + 4) + 8) + (12 * bLean + 16)) +
    ((2 * bLean) * (14 + 7 * b0) + 6 * b0 + 32)
  mCl := cCl + ell + 1
  eCl := 2 + mCl + mCl * mCl
  clScr := 3 * eCl + 22 * mCl + 19 * (mCl * mCl)
  witScr := 8 * bCap + bCap * bCap + 4
  mx := clScr
  if mx < witScr {
    mx := witScr
  }
  return (2 + 2 * (k * n + 1)) + 9 + leanNeed + 2 * cap + (3 * bCap + mx)
}

def dynComputeShrinkScrSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (M, k, n) args =>
    ⌜args = [M, k, n, leanSmallClosureC k, dynEllAut k, dynBagCap k, dynCap M k n] ∧
      1 ≤ M ∧ dynShrinkScrWords M k n + 64 < 2 ^ ws⌝
  post := fun (M, k, n) args o =>
    ⌜args = [M, k, n, leanSmallClosureC k, dynEllAut k, dynBagCap k, dynCap M k n] ∧
      o = dynShrinkScrWords M k n⌝

set_option maxHeartbeats 800000 in
theorem dynComputeShrinkScr_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynComputeShrinkScr) :
    Meets ws prog f ((dynComputeShrinkScrSpec ws).withCost fun _ _ => 150) := by
  sep_enter ⟨M, k, n⟩ with hM hws
  sep_words
  wr_set cCl := leanSmallClosureC k with h_cCl
  wr_set ell := dynEllAut k with h_ell
  wr_set B := dynBagCap k with h_B
  wr_set cap := dynCap M k n with h_cap
  wr_set leanN := dynShrinkLeanNeed M k n
  wr_set clS := clAutWrapScrWords cCl ell
  wr_set witS := witEvalScrWords ell
  wr_set shS := dynShrinkScrWords M k n with h_shS
  have hcl_eq : clS =
      3 * (2 + (cCl + ell + 1) + (cCl + ell + 1) * (cCl + ell + 1)) +
        22 * (cCl + ell + 1) + 19 * ((cCl + ell + 1) * (cCl + ell + 1)) :=
    clAutWrapScrWords_eq cCl ell
  have hwit_eq : witS = 8 * B + B * B + 4 := rfl
  have hsh_def : shS = (2 + 2 * (k * n + 1)) + 9 + leanN + 2 * cap + (3 * B + max clS witS) := rfl
  have hlean_def : leanN =
      8 + (8 + (M * (n + 1) + (3 * (M * (n + 1))) * ((3 * k + 3) + 4) + 8) +
        (12 * (M * (n + 1)) + 16)) +
        ((2 * (M * (n + 1))) * (14 + 7 * (3 * k + 3)) + 6 * (3 * k + 3) + 32) := rfl
  have hmx_cl : clS ≤ shS := by rw [hsh_def]; have := le_max_left clS witS; wr_omega
  have hmx_wit : witS ≤ shS := by rw [hsh_def]; have := le_max_right clS witS; wr_omega
  have hlean_le : leanN ≤ shS := by rw [hsh_def]; wr_omega
  have hbLean_pos : 1 ≤ M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
  have hn1_le : n + 1 ≤ leanN := by
    have h1 : n + 1 ≤ M * (n + 1) := Nat.le_mul_of_pos_left _ hM
    rw [hlean_def]; wr_omega
  have h7b0_le : 14 + 7 * (3 * k + 3) ≤ leanN := by
    have h1 : 14 + 7 * (3 * k + 3) ≤ (2 * (M * (n + 1))) * (14 + 7 * (3 * k + 3)) :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    rw [hlean_def]; wr_omega
  have hwsS : shS + 64 < 2 ^ ws := hws
  have hkeep := RefKeep.intro (And.intro h_cCl (And.intro h_ell (And.intro h_B (And.intro h_cap h_shS))))
  clear hws h_cCl h_ell h_B h_cap h_shS
  clear_value cCl ell B cap leanN clS witS shS
  sep_step; subst bLean
  sep_step; subst b0
  sep_step; rw [← hlean_def] at hleanNeed; subst leanNeed
  sep_step; subst mCl
  sep_step; subst eCl
  sep_step; rw [← hcl_eq] at hclScr; subst clScr
  sep_step; rw [← hwit_eq] at hwitScr; subst witScr
  sep_step -- mx := clScr
  sep_step -- if mx < witScr
  · sep_step -- mx := witScr
    have hmax : max clS witS = witS := max_eq_right (by wr_omega)
    obtain ⟨hcCl, hell, hB, hcap, hsh_eq⟩ := hkeep.get
    have hret_eq : 2 + 2 * (k * n + 1) + 9 + leanN + 2 * cap + (3 * B + witS) = shS := by
      rw [hsh_def, hmax]
    sep_step -- return
  · sep_step -- skip
    have hmax : max clS witS = clS := max_eq_left (by wr_omega)
    obtain ⟨hcCl, hell, hB, hcap, hsh_eq⟩ := hkeep.get
    have hret_eq : 2 + 2 * (k * n + 1) + 9 + leanN + 2 * cap + (3 * B + clS) = shS := by
      rw [hsh_def, hmax]
    sep_step -- return

/-- Helper value: the zeta-table + evaluator prefix of `refRefineScrFactor`'s inner sum. -/
def dynRefTabVal (k : ℕ) : ℕ :=
  let cCl := leanSmallClosureC k
  let ell := dynEllAut k
  let tw := 2 * k + 1
  let W := cCl + ell
  let qW := bkStateWords tw W
  let Z := zetaEntryWords tw W ell
  let capOut := bkMaxStates tw W
  let tabCap := zetaMaxEntries tw W ell
  let evalW := zetaEvalScrWords tw W
  tabCap * Z + capOut * qW + evalW

/-- Computes `dynRefTabVal k` in `O_{k}(1)` time using `powP` and `refEvalScr`. -/
wram_def dynComputeRefTab (powP evalP : ℕ) (k, cCl, ell, bCap) {
  vTw := 2 * k + 1
  vW := cCl + ell
  vMN := 2 * ((vW + 1) * (vW + 1)) + 7 * (vW + 1)
  vQW := 1 + vMN * (vW + 2 * vTw + 6)
  vZ := 3 + bCap * bCap + vQW
  vP1 := powP(2, vW + 1)
  vP2 := powP(2, 2 * vTw + 4)
  vPw := powP(((vMN + 1) * vP1) * vP2, vMN)
  vCapOut := (vMN + 1) * vPw
  vP3 := powP(2, bCap * bCap)
  vEvalW := evalP(vTw, vW, vMN, vQW)
  return (vP3 * vCapOut) * vZ + vCapOut * vQW + vEvalW
}

def dynComputeRefTabSpec (ws : ℕ) : Spec ℕ where
  pre := fun k args =>
    ⌜args = [k, leanSmallClosureC k, dynEllAut k, dynBagCap k] ∧
      dynRefTabVal k + 64 < 2 ^ ws⌝
  post := fun k args o =>
    ⌜args = [k, leanSmallClosureC k, dynEllAut k, dynBagCap k] ∧
      o = dynRefTabVal k⌝

def dynRefTabCost (Kpow Keval : ℕ) (k : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let tw := 2 * k + 1
  let W := leanSmallClosureC k + ell
  let mN := bkMaxNodes W
  Kpow * ((W + 1) + (2 * tw + 4) + mN + B * B + 4) + Keval + 160

private structure RefTabBounds (k ws : ℕ) : Prop where
  hmN_def : bkMaxNodes (leanSmallClosureC k + dynEllAut k) =
    2 * ((leanSmallClosureC k + dynEllAut k + 1) * (leanSmallClosureC k + dynEllAut k + 1)) +
      7 * (leanSmallClosureC k + dynEllAut k + 1)
  hqW_def : bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) =
    1 + bkMaxNodes (leanSmallClosureC k + dynEllAut k) *
      (leanSmallClosureC k + dynEllAut k + 2 * (2 * k + 1) + 6)
  hZ_def : zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) =
    3 + dynBagCap k * dynBagCap k + bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hcapOut_def : bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) =
    (bkMaxNodes (leanSmallClosureC k + dynEllAut k) + 1) *
      (((bkMaxNodes (leanSmallClosureC k + dynEllAut k) + 1) *
        2 ^ (leanSmallClosureC k + dynEllAut k + 1)) * 2 ^ (2 * (2 * k + 1) + 4)) ^
        bkMaxNodes (leanSmallClosureC k + dynEllAut k)
  htabCap_def : zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) =
    2 ^ (dynBagCap k * dynBagCap k) * bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hval_def : dynRefTabVal k =
    zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
      bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
    zetaEvalScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hp1_le : 2 ^ (leanSmallClosureC k + dynEllAut k + 1) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hp2_le : 2 ^ (2 * (2 * k + 1) + 4) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hp3_le : 2 ^ (dynBagCap k * dynBagCap k) ≤
    zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)
  hpw_le : (((bkMaxNodes (leanSmallClosureC k + dynEllAut k) + 1) *
      2 ^ (leanSmallClosureC k + dynEllAut k + 1)) * 2 ^ (2 * (2 * k + 1) + 4)) ^
      bkMaxNodes (leanSmallClosureC k + dynEllAut k) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hm1p1_le : (bkMaxNodes (leanSmallClosureC k + dynEllAut k) + 1) *
      2 ^ (leanSmallClosureC k + dynEllAut k + 1) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hbase_le : ((bkMaxNodes (leanSmallClosureC k + dynEllAut k) + 1) *
      2 ^ (leanSmallClosureC k + dynEllAut k + 1)) * 2 ^ (2 * (2 * k + 1) + 4) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hbase_pos : 0 < ((bkMaxNodes (leanSmallClosureC k + dynEllAut k) + 1) *
      2 ^ (leanSmallClosureC k + dynEllAut k + 1)) * 2 ^ (2 * (2 * k + 1) + 4)
  hcapOut_mul : bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
      bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hqW_le : bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
      bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  htabCap_mul : zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) ≤
    zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)
  hZ_le : zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) ≤
    zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)
  hW1_le_mN : leanSmallClosureC k + dynEllAut k + 1 ≤
    bkMaxNodes (leanSmallClosureC k + dynEllAut k)
  hW1_2_le_mN : (leanSmallClosureC k + dynEllAut k + 1) * (leanSmallClosureC k + dynEllAut k + 1) ≤
    bkMaxNodes (leanSmallClosureC k + dynEllAut k)
  hmN_le_qW : bkMaxNodes (leanSmallClosureC k + dynEllAut k) ≤
    bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  h2tw4_le_qW : 2 * (2 * k + 1) + 4 ≤
    bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  hB2_le_Z : dynBagCap k * dynBagCap k ≤
    zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)
  h2cap_le : bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
      bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) ≤
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
      bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
  h2tab_le : zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) ≤
    zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)
  hws : dynRefTabVal k + 64 < 2 ^ ws

private lemma mkRefTabBounds {k ws : ℕ} (hws : dynRefTabVal k + 64 < 2 ^ ws) :
    RefTabBounds k ws := by
  wr_set cCl := leanSmallClosureC k
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set tw := 2 * k + 1
  wr_set W := cCl + ell
  wr_set mN := bkMaxNodes W
  wr_set qW := bkStateWords tw W
  wr_set Z := zetaEntryWords tw W ell
  wr_set capOut := bkMaxStates tw W
  wr_set tabCap := zetaMaxEntries tw W ell
  have hmN_def : mN = 2 * ((W + 1) * (W + 1)) + 7 * (W + 1) := by unfold mN bkMaxNodes; ring
  have hqW_def : qW = 1 + mN * (W + 2 * tw + 6) := rfl
  have hZ_def : Z = 3 + B * B + qW := rfl
  have hcapOut_def : capOut = (mN + 1) * (((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4)) ^ mN := rfl
  have htabCap_def : tabCap = 2 ^ (B * B) * capOut := rfl
  have hmN_pos : 2 ≤ mN := by rw [hmN_def]; wr_omega
  have hqW_ge2 : 2 ≤ qW := by
    rw [hqW_def]; have : 1 ≤ mN * (W + 2 * tw + 6) := Nat.mul_pos (by wr_omega) (by wr_omega); wr_omega
  have hZ_ge2 : 2 ≤ Z := by rw [hZ_def]; wr_omega
  have hbase_pos : 0 < ((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos mN) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have hcapOut_ge2 : 2 ≤ capOut := by
    rw [hcapOut_def]
    have h1 : 1 ≤ (((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4)) ^ mN := Nat.one_le_pow _ _ hbase_pos
    have h2 : (mN + 1) * 1 ≤ (mN + 1) * (((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4)) ^ mN :=
      Nat.mul_le_mul_left _ h1
    wr_omega
  have htabCap_ge2 : 2 ≤ tabCap := by
    rw [htabCap_def]
    have := Nat.mul_le_mul_right capOut (Nat.two_pow_pos (B * B)); wr_omega
  have hbase_le : ((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4) ≤ capOut := by
    rw [hcapOut_def]
    wr_set base := ((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4)
    calc base = base ^ 1 := (Nat.pow_one _).symm
      _ ≤ base ^ mN := Nat.pow_le_pow_right hbase_pos (by wr_omega)
      _ ≤ (mN + 1) * base ^ mN := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hm1p1_le : (mN + 1) * 2 ^ (W + 1) ≤ capOut :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hbase_le
  have hp1_le : 2 ^ (W + 1) ≤ capOut :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos mN)) hm1p1_le
  have hp2_le : 2 ^ (2 * tw + 4) ≤ capOut :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos mN) (Nat.two_pow_pos _))) hbase_le
  have hp3_le : 2 ^ (B * B) ≤ tabCap := by
    rw [htabCap_def]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hpw_le : (((mN + 1) * 2 ^ (W + 1)) * 2 ^ (2 * tw + 4)) ^ mN ≤ capOut := by
    rw [hcapOut_def]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h2cap_le : capOut + qW ≤ capOut * qW := by wr_nlinarith
  have h2tab_le : tabCap + Z ≤ tabCap * Z := by wr_nlinarith
  have hW1_le_mN : W + 1 ≤ mN := by rw [hmN_def]; wr_omega
  have hW1_2_le_mN : (W + 1) * (W + 1) ≤ mN := by rw [hmN_def]; wr_omega
  have hmN_le_qW : mN ≤ qW := by
    rw [hqW_def]; have := Nat.le_mul_of_pos_right mN (show 0 < W + 2 * tw + 6 by wr_omega); wr_omega
  have h2tw4_le_qW : 2 * tw + 4 ≤ qW := by
    rw [hqW_def]; have := Nat.le_mul_of_pos_left (W + 2 * tw + 6) (show 0 < mN by wr_omega); wr_omega
  have hB2_le_Z : B * B ≤ Z := by rw [hZ_def]; wr_omega
  exact ⟨hmN_def, hqW_def, hZ_def, hcapOut_def, htabCap_def, rfl,
    hp1_le, hp2_le, hp3_le, hpw_le, hm1p1_le, hbase_le, hbase_pos,
    Nat.le_mul_of_pos_right capOut (Nat.lt_of_lt_of_le (by decide) hqW_ge2),
    Nat.le_mul_of_pos_left qW (Nat.lt_of_lt_of_le (by decide) hcapOut_ge2),
    Nat.le_mul_of_pos_right tabCap (Nat.lt_of_lt_of_le (by decide) hZ_ge2),
    Nat.le_mul_of_pos_left Z (Nat.lt_of_lt_of_le (by decide) htabCap_ge2),
    hW1_le_mN, hW1_2_le_mN, hmN_le_qW, h2tw4_le_qW, hB2_le_Z, h2cap_le, h2tab_le, hws⟩

private structure RefTabKeep (k cCl ell B tw W mN qW evalW tabCap Z capOut : ℕ) : Prop where
  hcCl : cCl = leanSmallClosureC k
  hell : ell = dynEllAut k
  hB : B = dynBagCap k
  htw : tw = 2 * k + 1
  hW : W = cCl + ell
  hmN : mN = bkMaxNodes W
  hqW : qW = bkStateWords tw W
  hevalW : evalW = zetaEvalScrWords tw W
  hval : tabCap * Z + capOut * qW + evalW = dynRefTabVal k

theorem dynComputeRefTab_meets {ws : ℕ} {prog : Program} {f powP evalP : ℕ}
    {Kpow Keval : ℕ}
    (hp : prog.procs[f]? = some (dynComputeRefTab powP evalP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1)))
    (heval : Meets ws prog evalP ((refEvalScrSpec ws).withCost fun _ _ => Keval)) :
    Meets ws prog f ((dynComputeRefTabSpec ws).withCost fun k _ =>
      dynRefTabCost Kpow Keval k) := by
  sep_enter k with hws
  sep_words
  obtain ⟨hmN_def, hqW_def, hZ_def, hcapOut_def, htabCap_def, hval_def,
    hp1_le, hp2_le, hp3_le, hpw_le, hm1p1_le, hbase_le, hbase_pos,
    hcapOut_mul, hqW_le, htabCap_mul, hZ_le,
    hW1_le_mN, hW1_2_le_mN, hmN_le_qW, h2tw4_le_qW, hB2_le_Z, h2cap_le, h2tab_le, hws'⟩ :=
    mkRefTabBounds hws
  clear hws
  wr_set cCl := leanSmallClosureC k with h_cCl
  wr_set ell := dynEllAut k with h_ell
  wr_set B := dynBagCap k with h_B
  wr_set tw := 2 * k + 1 with h_tw
  wr_set W := cCl + ell with h_W
  wr_set mN := bkMaxNodes W with h_mN
  wr_set qW := bkStateWords tw W with h_qW
  wr_set Z := zetaEntryWords tw W ell
  wr_set capOut := bkMaxStates tw W
  wr_set tabCap := zetaMaxEntries tw W ell
  wr_set evalW := zetaEvalScrWords tw W with h_evalW
  wr_set p1V := 2 ^ (W + 1)
  wr_set p2V := 2 ^ (2 * tw + 4)
  wr_set p3V := 2 ^ (B * B)
  wr_set pwV := (((mN + 1) * p1V) * p2V) ^ mN
  have hp1V_def : 2 ^ (W + 1) = p1V := rfl
  have hp2V_def : 2 ^ (2 * tw + 4) = p2V := rfl
  have hp3V_def : 2 ^ (B * B) = p3V := rfl
  have hpwV_def : (((mN + 1) * p1V) * p2V) ^ mN = pwV := rfl
  have hcapOut_pw : (mN + 1) * pwV = capOut := hcapOut_def.symm
  have htabCap_p3 : p3V * capOut = tabCap := htabCap_def.symm
  have hW_eq : cCl + ell = W := rfl
  have htw_eq : 2 * k + 1 = tw := rfl
  have hws_op : tabCap * Z + capOut * qW + evalW + 64 < 2 ^ ws := by rw [← hval_def]; exact hws'
  have hkeep : RefTabKeep k cCl ell B tw W mN qW evalW tabCap Z capOut :=
    ⟨h_cCl, h_ell, h_B, h_tw, h_W, h_mN, h_qW, h_evalW, hval_def.symm⟩
  clear hws' hval_def hcapOut_def htabCap_def h_cCl h_ell h_B h_tw h_W h_mN h_qW h_evalW
  clear_value cCl ell B tw W mN qW Z capOut tabCap evalW p1V p2V p3V pwV
  sep_step; rw [htw_eq] at hvTw; subst vTw
  sep_step; rw [hW_eq]
  sep_step; rw [← hmN_def] at hvMN; subst vMN
  sep_step; rw [← hqW_def] at hvQW; subst vQW
  sep_step; rw [← hZ_def] at hvZ; subst vZ
  have hp1_ws : 2 ^ (W + 1) + (W + 1) + 16 < 2 ^ ws := by rw [hp1V_def]; wr_omega
  sep_step from (2, W + 1); rw [hp1V_def] at hvP1; subst vP1; clear hp1_ws hp1V_def
  have hp2_ws : 2 ^ (2 * tw + 4) + (2 * tw + 4) + 16 < 2 ^ ws := by rw [hp2V_def]; wr_omega
  sep_step from (2, 2 * tw + 4); rw [hp2V_def] at hvP2; subst vP2; clear hp2_ws hp2V_def
  have hpw_ws : (((mN + 1) * p1V) * p2V) ^ mN + mN + 16 < 2 ^ ws := by rw [hpwV_def]; wr_omega
  sep_step from (((mN + 1) * p1V) * p2V, mN); rw [hpwV_def] at hvPw; subst vPw; clear hpw_ws hpwV_def
  have hcapOut_ws : (mN + 1) * pwV < 2 ^ ws := by rw [hcapOut_pw]; wr_omega
  sep_step; rw [hcapOut_pw] at hvCapOut; subst vCapOut; clear hcapOut_ws hcapOut_pw
  have hp3_ws : 2 ^ (B * B) + B * B + 16 < 2 ^ ws := by rw [hp3V_def]; wr_omega
  sep_step from (2, B * B); rw [hp3V_def] at hvP3; subst vP3; clear hp3_ws hp3V_def
  have hev_mN : mN = bkMaxNodes W := hkeep.hmN
  have hev_qW : qW = bkStateWords tw W := hkeep.hqW
  have hev_ws : zetaEvalScrWords tw W + 32 < 2 ^ ws := by rw [← hkeep.hevalW]; wr_omega
  sep_step from (tw, W); rw [← hkeep.hevalW]
  clear hev_mN hev_qW hev_ws
  have hret_ws : (p3V * capOut) * Z + capOut * qW + evalW < 2 ^ ws := by
    rw [htabCap_p3]; wr_omega
  have hret_t : p3V * capOut < 2 ^ ws := by rw [htabCap_p3]; wr_omega
  have hret_tz : (p3V * capOut) * Z < 2 ^ ws := by rw [htabCap_p3]; wr_omega
  have hret_eq : (p3V * capOut) * Z + capOut * qW + evalW = dynRefTabVal k := by
    rw [htabCap_p3, hkeep.hval]
  have hcCl_p := hkeep.hcCl
  have hell_p := hkeep.hell
  have hB_p := hkeep.hB
  sep_step
  rw [hkeep.hmN, hkeep.hW, hkeep.hcCl, hkeep.hell, hkeep.hB, hkeep.htw]
  unfold dynRefTabCost; dsimp only
  push_cast; wr_linarith only []

/-- Computes `refRefineScrFactor M k` in `O_{k}(1)` time using `powP` and `dynComputeRefTab`. -/
wram_def dynComputeRefScrFac (powP tabP : ℕ) (mFac, k, cCl, ell, bCap) {
  vTab := tabP(k, cCl, ell, bCap)
  vW := cCl + ell
  vMN := 2 * ((vW + 1) * (vW + 1)) + 7 * (vW + 1)
  vS := 2 * (2 * k + 1) + 3
  vInsW := 3 * vMN + 2 * vS + vS * vS
  vMCl := vW + 1
  vClScr := 3 * (2 + vMCl + vMCl * vMCl) + 22 * vMCl + 19 * (vMCl * vMCl)
  vWitScr := 8 * bCap + bCap * bCap + 4
  vWb6 := powP(vW + bCap + 8, 6)
  vPB4 := powP(2, bCap + 4)
  return ((mFac + 1) * vPB4) * (vTab + vInsW + vClScr + vWitScr + vWb6)
}

def dynComputeRefScrFacSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (M, k) args =>
    ⌜args = [M, k, leanSmallClosureC k, dynEllAut k, dynBagCap k] ∧
      refRefineScrFactor M k + 64 < 2 ^ ws⌝
  post := fun (M, k) args o =>
    ⌜args = [M, k, leanSmallClosureC k, dynEllAut k, dynBagCap k] ∧
      o = refRefineScrFactor M k⌝

def dynRefScrFacCost (Kpow Ktab : ℕ) (k : ℕ) : ℕ :=
  let B := dynBagCap k
  Ktab + Kpow * ((B + 4) + 6 + 2) + 160

private structure RefScrKeep (M k cCl ell B tabV pB4V inner : ℕ) : Prop where
  hcCl : cCl = leanSmallClosureC k
  hell : ell = dynEllAut k
  hB : B = dynBagCap k
  htab : tabV = dynRefTabVal k
  hfac : ((M + 1) * pB4V) * inner = refRefineScrFactor M k

theorem dynComputeRefScrFac_meets {ws : ℕ} {prog : Program} {f powP tabP : ℕ}
    {Kpow : ℕ} {Ktab : ℕ → ℕ}
    (hp : prog.procs[f]? = some (dynComputeRefScrFac powP tabP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1)))
    (htab : Meets ws prog tabP ((dynComputeRefTabSpec ws).withCost fun k _ => Ktab k)) :
    Meets ws prog f ((dynComputeRefScrFacSpec ws).withCost fun (_, k) _ =>
      dynRefScrFacCost Kpow (Ktab k) k) := by
  sep_enter ⟨M, k⟩ with hws
  sep_words
  wr_set cCl := leanSmallClosureC k with h_cCl
  wr_set ell := dynEllAut k with h_ell
  wr_set B := dynBagCap k with h_B
  wr_set tw := 2 * k + 1
  wr_set W := cCl + ell
  wr_set mN := bkMaxNodes W
  wr_set tabV := dynRefTabVal k with h_tabV
  wr_set insW := zetaInsScrWords tw W
  wr_set clScr := clAutWrapScrWords cCl ell
  wr_set witScr := witEvalScrWords ell
  wr_set wb6V := (W + B + 8) ^ 6
  wr_set pB4V := 2 ^ (B + 4)
  wr_set inner := tabV + insW + clScr + witScr + wb6V
  have hfac_eq : ((M + 1) * pB4V) * inner = refRefineScrFactor M k := by
    unfold refRefineScrFactor inner tabV dynRefTabVal insW clScr witScr wb6V pB4V tw W
    ring
  have hws_op : ((M + 1) * pB4V) * inner + 64 < 2 ^ ws := by rw [hfac_eq]; exact hws
  have hmN_def : mN = 2 * ((W + 1) * (W + 1)) + 7 * (W + 1) := by unfold mN bkMaxNodes; ring
  have hinsW_def : insW = 3 * mN + 2 * (2 * (2 * k + 1) + 3) + (2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 3) := by
    unfold insW zetaInsScrWords tw; ring
  have hcl_eq : clScr =
      3 * (2 + (W + 1) + (W + 1) * (W + 1)) + 22 * (W + 1) + 19 * ((W + 1) * (W + 1)) :=
    clAutWrapScrWords_eq cCl ell
  have hwit_eq : witScr = 8 * B + B * B + 4 := rfl
  have hW_eq : cCl + ell = W := rfl
  have hwb6V_def : (W + B + 8) ^ 6 = wb6V := rfl
  have hpB4V_def : 2 ^ (B + 4) = pB4V := rfl
  have hinner_eq : tabV + insW + clScr + witScr + wb6V = inner := rfl
  have hinner_ge2 : 2 ≤ inner := by rw [← hinner_eq, hwit_eq]; wr_omega
  have hcoef_pos : 1 ≤ (M + 1) * pB4V := Nat.mul_pos (Nat.succ_pos M) (Nat.two_pow_pos _)
  have hinner_le : inner ≤ ((M + 1) * pB4V) * inner := Nat.le_mul_of_pos_left _ hcoef_pos
  have hcoef_le : (M + 1) * pB4V ≤ ((M + 1) * pB4V) * inner := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hM1_le : M + 1 ≤ (M + 1) * pB4V := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hpB4_le : pB4V ≤ (M + 1) * pB4V := Nat.le_mul_of_pos_left _ (Nat.succ_pos M)
  have hwb_le : W + B + 8 ≤ wb6V := by
    calc W + B + 8 = (W + B + 8) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (W + B + 8) ^ 6 := Nat.pow_le_pow_right (by wr_omega) (by decide)
  have hpB4_add : pB4V + (B + 4) ≤ ((M + 1) * pB4V) * inner := by
    have hlt : B + 4 < pB4V := Nat.lt_two_pow_self
    have h2m : ((M + 1) * pB4V) * 2 ≤ ((M + 1) * pB4V) * inner := Nat.mul_le_mul_left _ hinner_ge2
    wr_omega
  have hW1_2_le_mN : (W + 1) * (W + 1) ≤ mN := by rw [hmN_def]; wr_omega
  have hS2_le_ins : (2 * (2 * k + 1) + 3) * (2 * (2 * k + 1) + 3) ≤ insW := by rw [hinsW_def]; wr_omega
  have hW1_2_le_cl : (W + 1) * (W + 1) ≤ clScr := by rw [hcl_eq]; wr_omega
  have hEcl_le_cl : 2 + (W + 1) + (W + 1) * (W + 1) ≤ clScr := by rw [hcl_eq]; wr_omega
  have hB2_le_wit : B * B ≤ witScr := by rw [hwit_eq]; wr_omega
  have hkeep : RefScrKeep M k cCl ell B tabV pB4V inner := ⟨h_cCl, h_ell, h_B, h_tabV, hfac_eq⟩
  clear hws hfac_eq h_cCl h_ell h_B h_tabV hcoef_pos
  clear_value cCl ell B tw W mN tabV insW clScr witScr wb6V pB4V inner
  have htab_ws : dynRefTabVal k + 64 < 2 ^ ws := by rw [← hkeep.htab]; wr_omega
  have hcCl_arg : cCl = leanSmallClosureC k := hkeep.hcCl
  have hell_arg : ell = dynEllAut k := hkeep.hell
  have hB_arg : B = dynBagCap k := hkeep.hB
  sep_step from k; rw [← hkeep.htab]
  clear htab_ws hcCl_arg hell_arg hB_arg
  sep_step; rw [hW_eq]
  sep_step; rw [← hmN_def] at hvMN; subst vMN
  sep_step; subst vS
  sep_step; rw [← hinsW_def] at hvInsW; subst vInsW
  sep_step
  sep_step; rw [← hcl_eq] at hvClScr; subst vClScr
  sep_step; rw [← hwit_eq] at hvWitScr; subst vWitScr
  have hwb6_ws : (W + B + 8) ^ 6 + 6 + 16 < 2 ^ ws := by rw [hwb6V_def]; wr_omega
  sep_step from (W + B + 8, 6); rw [hwb6V_def] at hvWb6; subst vWb6; clear hwb6_ws hwb6V_def
  have hpB4_ws : 2 ^ (B + 4) + (B + 4) + 16 < 2 ^ ws := by rw [hpB4V_def]; wr_omega
  sep_step from (2, B + 4); rw [hpB4V_def] at hvPB4; subst vPB4; clear hpB4_ws hpB4V_def
  have hret_ws : ((M + 1) * pB4V) * (tabV + insW + clScr + witScr + wb6V) < 2 ^ ws := by
    rw [hinner_eq]; wr_omega
  have hret_eq : ((M + 1) * pB4V) * (tabV + insW + clScr + witScr + wb6V) =
      refRefineScrFactor M k := by rw [hinner_eq, hkeep.hfac]
  have hcCl_p : cCl = leanSmallClosureC k := hkeep.hcCl
  have hell_p : ell = dynEllAut k := hkeep.hell
  have hB_p : B = dynBagCap k := hkeep.hB
  sep_step
  rw [hkeep.hB]
  unfold dynRefScrFacCost; dsimp only
  push_cast; wr_linarith only []

end ParamCalculators

end MinorDecomp.Dyn
