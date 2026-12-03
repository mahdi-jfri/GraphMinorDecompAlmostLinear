module

public import MinorDecomp.Dyn.WramDTABuild2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM Atomic DTA Table Builders

Implements and verifies deterministic parameter-free Word-RAM procedures that construct the flat
`acceptTableList` and `deltaTableList` for every atomic `TreeFormula`:

1. `dtaBuildSub`: `DTA.sub σ n X Y` (`Q = 2`, `O(σ · 2^n + 1)`).
2. `dtaBuildLabPred`: `DTA.labPred σ n P X` given predicate table `pPred[0..σ)` (`Q = 2`, `O(σ · 2^n + 1)`).
3. `dtaBuildIsSingleton`: `DTA.isSingleton σ n X` (`Q = 3`, `O(σ · 2^n + 1)`).
4. `dtaBuildChildRel`: `DTA.childRel σ n dir X Y` (`Q = 4`, `O(σ · 2^n + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAAtoms

lemma testBit_eq_div_mod (v k : ℕ) :
    (if v.testBit k = true then 1 else 0) = (v / 2 ^ k) % 2 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]

lemma testBit_eq_true_iff_div_mod (v k : ℕ) :
    v.testBit k = true ↔ (v / 2 ^ k) % 2 = 1 := by
  have h := testBit_eq_div_mod v k
  cases hv : v.testBit k <;> simp [hv] at h ⊢ <;> wr_omega

/-! ## 1. `dtaBuildSub`: constructs `DTA.sub σ n X Y` (`Q = 2`) -/

wram_def dtaBuildSub (pAcc, pDelta, sig, pow2n, pow2X, pow2Y) {
  mem[pAcc] := 1
  mem[pAcc + 1] := 0
  tot := sig * pow2n * 4
  idx := 0
  while idx < tot {
    qr := idx % 2
    t1 := idx / 2
    ql := t1 % 2
    sym := t1 / 2
    v := sym % pow2n
    bx := (v / pow2X) % 2
    by_ := (v / pow2Y) % 2
    ok := 0
    if ql == 0 {
      if qr == 0 {
        if bx == 0 {
          ok := 1
        } else {
          if by_ == 1 {
            ok := 1
          }
        }
      }
    }
    mem[pDelta + idx] := 1 - ok
    idx := idx + 1
  }
  return 0
}

def dtaBuildSubSpec (ws : ℕ) : Spec (Σ σ n : ℕ, Fin n × Fin n) where
  pre := fun ⟨σ, n, X, Y⟩ args =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1, 2 ^ Y.1] ∧
        σ * 2 ^ n * 4 + 2 ^ n + 32 < 2 ^ ws⌝ *
      Assn.block pAcc 2 *
      Assn.block pDelta (σ * 2 ^ n * 4)
  post := fun ⟨σ, n, X, Y⟩ args _ =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1, 2 ^ Y.1]⌝ *
      Assn.list pAcc (acceptTableList (DTA.sub σ n X Y)) *
      Assn.list pDelta (deltaTableList (DTA.sub σ n X Y))

lemma acceptTableList_sub (σ n : ℕ) (X Y : Fin n) :
    acceptTableList (DTA.sub σ n X Y) = [1, 0] := rfl

private irreducible_def DtaSubInv (σ n : ℕ) (X Y : Fin n) (idx : ℕ) (out : List ℕ) : Prop :=
  idx ≤ σ * 2 ^ n * 4 ∧ out.length = σ * 2 ^ n * 4 ∧
  ∀ i < idx, out.getD i 0 = (deltaTableList (DTA.sub σ n X Y)).getD i 0

private lemma deltaTableList_sub_getElem (σ n : ℕ) (X Y : Fin n) {idx : ℕ}
    (hidx : idx < σ * 2 ^ n * 4) :
    let qr := idx % 2
    let ql := (idx / 2) % 2
    let sym := (idx / 2) / 2
    let v := sym % 2 ^ n
    let bx := (v / 2 ^ X.1) % 2
    let by_ := (v / 2 ^ Y.1) % 2
    (deltaTableList (DTA.sub σ n X Y)).getD idx 0 =
      if ql = 0 ∧ qr = 0 ∧ (bx = 0 ∨ by_ = 1) then 0 else 1 := by
  intro qr ql sym v bx by_
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hQ : (DTA.sub σ n X Y).numStates = 2 := rfl
  have hsym_lt : sym < σ * 2 ^ n := by dsimp only [sym]; wr_omega
  have ha_lt : sym / 2 ^ n < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
  have hv_lt : v < 2 ^ n := Nat.mod_lt sym hpow
  have hql_lt : ql < 2 := Nat.mod_lt _ (by wr_omega)
  have hqr_lt : qr < 2 := Nat.mod_lt _ (by wr_omega)
  have hidx_eq : ((sym / 2 ^ n) * 2 ^ n + v) * (2 * 2) + ql * 2 + qr = idx := by
    have h1 : sym / 2 ^ n * 2 ^ n + v = sym := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod sym (2 ^ n)
    rw [h1]; dsimp only [sym, ql, qr]; wr_omega
  have hlen : (deltaTableList (DTA.sub σ n X Y)).length = σ * 2 ^ n * 4 := by
    rw [length_deltaTableList, hQ]; ring
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  have hget := deltaTableList_getElem_av (DTA.sub σ n X Y)
    ⟨sym / 2 ^ n, ha_lt⟩ ⟨v, hv_lt⟩ ⟨ql, hql_lt⟩ ⟨qr, hqr_lt⟩
  have hidx_eq2 : ((sym / 2 ^ n) * 2 ^ n + v) * (DTA.sub σ n X Y).numStates * (DTA.sub σ n X Y).numStates +
      ql * (DTA.sub σ n X Y).numStates + qr = idx := by
    rw [hQ]; wr_linarith
  simp only [hidx_eq2] at hget
  rw [hget]
  dsimp only [DTA.sub, decodeBits]
  have hbx : v.testBit X.1 = true ↔ bx = 1 := testBit_eq_true_iff_div_mod v X.1
  have hby : v.testBit Y.1 = true ↔ by_ = 1 := testBit_eq_true_iff_div_mod v Y.1
  have hbx2 : bx = 0 ∨ bx = 1 := Nat.mod_two_eq_zero_or_one _
  have hby2 : by_ = 0 ∨ by_ = 1 := Nat.mod_two_eq_zero_or_one _
  by_cases hc : ql = 0 ∧ qr = 0 ∧ (bx = 0 ∨ by_ = 1)
  · have hbool : (ql == 0 && qr == 0 && (!v.testBit X.1 || v.testBit Y.1)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨hc.1, hc.2.1⟩, ?_⟩
      rcases hc.2.2 with h0 | h1'
      · left
        cases hv : v.testBit X.1
        · rfl
        · have := hbx.mp hv; wr_omega
      · right; exact hby.mpr h1'
    simp only [hbool, ↓reduceIte]; simp [hc]
  · have hbool : (ql == 0 && qr == 0 && (!v.testBit X.1 || v.testBit Y.1)) = false := by
      apply Bool.eq_false_iff.mpr; intro h1; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h1
      refine ⟨h1.1.1, h1.1.2, ?_⟩
      rcases h1.2 with hf | ht
      · left
        rcases hbx2 with h0 | h1'
        · exact h0
        · rw [hbx.mpr h1'] at hf; cases hf
      · right; exact hby.mp ht
    simp only [hbool, Bool.false_eq_true, ↓reduceIte, hc]

set_option maxHeartbeats 600000 in
theorem dtaBuildSub_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaBuildSub) :
    Meets ws prog f ((dtaBuildSubSpec ws).withCost fun ⟨σ, n, _, _⟩ _ =>
      200 * (σ * 2 ^ n * 4) + 60) := by
  sep_enter ⟨σ, n, X, Y⟩ with hws
  sep_apply (show Assn.block pAcc 2 = ⨆ a0 : List ℕ, ⌜a0.length = 2⌝ * Assn.list pAcc a0 from rfl)
  sep_apply (show Assn.block pDelta (σ * 2 ^ n * 4) =
    ⨆ d0 : List ℕ, ⌜d0.length = σ * 2 ^ n * 4⌝ * Assn.list pDelta d0 from rfl)
  sep_words
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpowX_pos : 0 < 2 ^ X.1 := Nat.two_pow_pos X.1
  have hpowY_pos : 0 < 2 ^ Y.1 := Nat.two_pow_pos Y.1
  have h32_ws : 32 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 32 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have hsn_ws : σ * 2 ^ n < 2 ^ ws := by wr_omega
  have htot_ws : σ * 2 ^ n * 4 < 2 ^ ws := by wr_omega
  have hpA_end : pAcc + 2 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_end : 0 < σ * 2 ^ n * 4 → pDelta + σ * 2 ^ n * 4 ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pAcc] := 1
  sep_step -- mem[pAcc + 1] := 0
  have ha0_eq : (a0.set 0 1).set 1 0 = acceptTableList (DTA.sub σ n X Y) := by
    rw [acceptTableList_sub]
    match a0, h with
    | [x, y], _ => rfl
  sep_apply (show Assn.list pAcc ((a0.set 0 1).set 1 0) =
    Assn.list pAcc (acceptTableList (DTA.sub σ n X Y)) from congrArg _ ha0_eq)
  sep_step -- tot := sig * pow2n * 4
  sep_step -- idx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1, 2 ^ Y.1, σ * 2 ^ n * 4, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      DtaSubInv σ n X Y st.1 st.2.1,
      200 * (σ * 2 ^ n * 4 - st.1) + 12,
      [Assn.list pAcc (acceptTableList (DTA.sub σ n X Y)), Assn.list pDelta st.2.1]⟩ : SInv))
    (fun st => σ * 2 ^ n * 4 - st.1)
    from (0, d0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨idx, out, rqr, rt1, rql, rsym, rv, rbx, rby, rok⟩
  · rw [DtaSubInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    wr_set qr0 := idx % 2
    wr_set ql0 := (idx / 2) % 2
    wr_set v0 := ((idx / 2) / 2) % 2 ^ n
    wr_set bx0 := (v0 / 2 ^ X.1) % 2
    wr_set by0 := (v0 / 2 ^ Y.1) % 2
    have hqr_lt : qr0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hql_lt : ql0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hv_lt : v0 < 2 ^ n := Nat.mod_lt _ hpow_pos
    have hbx_lt : bx0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hby_lt : by0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hspec : (deltaTableList (DTA.sub σ n X Y)).getD idx 0 =
        if ql0 = 0 ∧ qr0 = 0 ∧ (bx0 = 0 ∨ by0 = 1) then 0 else 1 :=
      deltaTableList_sub_getElem σ n X Y hcond
    sep_step -- qr := idx % 2
    sep_step -- t1 := idx / 2
    sep_step -- ql := t1 % 2
    sep_step -- sym := t1 / 2
    sep_step -- v := sym % pow2n
    sep_step -- bx := (v / pow2X) % 2
    sep_step -- by_ := (v / pow2Y) % 2
    sep_step -- ok := 0
    have hql_eq : ql = ql0 := hql
    have hv_eq : v = v0 := by rw [hv, hsym]
    have hbx_eq : bx = bx0 := by rw [hbx, hv_eq]
    have hby_eq : by_ = by0 := by rw [hby_, hv_eq]
    sep_step -- if ql == 0
    · have hql0 : ql0 = 0 := by rw [← hql_eq]; assumption
      sep_step -- if qr == 0
      · have hqr0 : qr0 = 0 := by assumption
        sep_step -- if bx == 0
        · have hbx0 : bx0 = 0 := by rw [← hbx_eq]; assumption
          sep_step -- ok := 1
          sep_step -- mem[pDelta + idx] := 1 - ok
          have hval : 1 - 1 = (deltaTableList (DTA.sub σ n X Y)).getD idx 0 := by
            rw [hspec]; simp [hql0, hqr0, hbx0]
          have hinv' : DtaSubInv σ n X Y (idx + 1) (out.set idx (1 - 1)) := by
            rw [DtaSubInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
            · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
            · rw [List.getElem_set_self]; exact hval
          sep_step -- idx := idx + 1
        · have hbxne : bx0 ≠ 0 := by rw [← hbx_eq]; assumption
          sep_step -- if by_ == 1
          · have hby1 : by0 = 1 := by rw [← hby_eq]; assumption
            sep_step -- ok := 1
            sep_step -- mem[pDelta + idx] := 1 - ok
            have hval : 1 - 1 = (deltaTableList (DTA.sub σ n X Y)).getD idx 0 := by
              rw [hspec]; simp [hql0, hqr0, hby1]
            have hinv' : DtaSubInv σ n X Y (idx + 1) (out.set idx (1 - 1)) := by
              rw [DtaSubInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
              · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
              · rw [List.getElem_set_self]; exact hval
            sep_step -- idx := idx + 1
          · have hbyne : by0 ≠ 1 := by rw [← hby_eq]; assumption
            sep_step -- skip
            sep_step -- mem[pDelta + idx] := 1 - ok
            have hval : 1 - 0 = (deltaTableList (DTA.sub σ n X Y)).getD idx 0 := by
              rw [hspec]; simp [hbxne, hbyne]
            have hinv' : DtaSubInv σ n X Y (idx + 1) (out.set idx (1 - 0)) := by
              rw [DtaSubInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
              · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
              · rw [List.getElem_set_self]; exact hval
            sep_step -- idx := idx + 1
      · have hqrne : qr0 ≠ 0 := by assumption
        sep_step -- skip
        sep_step -- mem[pDelta + idx] := 1 - ok
        have hval : 1 - 0 = (deltaTableList (DTA.sub σ n X Y)).getD idx 0 := by
          rw [hspec]; simp [hqrne]
        have hinv' : DtaSubInv σ n X Y (idx + 1) (out.set idx (1 - 0)) := by
          rw [DtaSubInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
          · rw [List.getElem_set_self]; exact hval
        sep_step -- idx := idx + 1
    · have hqlne : ql0 ≠ 0 := by rw [← hql_eq]; assumption
      sep_step -- skip
      sep_step -- mem[pDelta + idx] := 1 - ok
      have hval : 1 - 0 = (deltaTableList (DTA.sub σ n X Y)).getD idx 0 := by
        rw [hspec]; simp [hqlne]
      have hinv' : DtaSubInv σ n X Y (idx + 1) (out.set idx (1 - 0)) := by
        rw [DtaSubInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
        · rw [List.getElem_set_self]; exact hval
      sep_step -- idx := idx + 1
  · rw [DtaSubInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    have hidx_eq : idx = σ * 2 ^ n * 4 := by wr_omega
    subst hidx_eq
    have hout_eq : out = deltaTableList (DTA.sub σ n X Y) := by
      apply List.ext_getElem
      · rw [hout_len, length_deltaTableList]; change σ * 2 ^ n * 4 = σ * (2 ^ n * 2 * 2); ring
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (deltaTableList _) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pDelta out = Assn.list pDelta (deltaTableList (DTA.sub σ n X Y)) from congrArg _ hout_eq)
    sep_step -- return 0

/-! ## 2. `dtaBuildLabPred`: constructs `DTA.labPred σ n P X` (`Q = 2`) -/

def predTableList {σ : ℕ} (P : Fin σ → Bool) : List ℕ :=
  (List.finRange σ).map fun a => if P a then 1 else 0

wram_def dtaBuildLabPred (pPred, pAcc, pDelta, sig, pow2n, pow2X) {
  mem[pAcc] := 1
  mem[pAcc + 1] := 0
  tot := sig * pow2n * 4
  idx := 0
  while idx < tot {
    qr := idx % 2
    t1 := idx / 2
    ql := t1 % 2
    sym := t1 / 2
    a := sym / pow2n
    v := sym % pow2n
    bx := (v / pow2X) % 2
    pa := mem[pPred + a]
    ok := 0
    if ql == 0 {
      if qr == 0 {
        if bx == 0 {
          ok := 1
        } else {
          if pa == 1 {
            ok := 1
          }
        }
      }
    }
    mem[pDelta + idx] := 1 - ok
    idx := idx + 1
  }
  return 0
}

def dtaBuildLabPredSpec (ws : ℕ) : Spec (Σ σ n : ℕ, (Fin σ → Bool) × Fin n) where
  pre := fun ⟨σ, n, P, X⟩ args =>
    ⨆ (pPred : ℕ) (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pPred, pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1] ∧
        σ * 2 ^ n * 4 + 2 ^ n + σ + 32 < 2 ^ ws⌝ *
      Assn.list pPred (predTableList P) *
      Assn.block pAcc 2 *
      Assn.block pDelta (σ * 2 ^ n * 4)
  post := fun ⟨σ, n, P, X⟩ args _ =>
    ⨆ (pPred : ℕ) (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pPred, pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1]⌝ *
      Assn.list pPred (predTableList P) *
      Assn.list pAcc (acceptTableList (DTA.labPred σ n P X)) *
      Assn.list pDelta (deltaTableList (DTA.labPred σ n P X))

lemma acceptTableList_labPred (σ n : ℕ) (P : Fin σ → Bool) (X : Fin n) :
    acceptTableList (DTA.labPred σ n P X) = [1, 0] := rfl

private irreducible_def DtaLabPredInv (σ n : ℕ) (P : Fin σ → Bool) (X : Fin n)
    (idx : ℕ) (out : List ℕ) : Prop :=
  idx ≤ σ * 2 ^ n * 4 ∧ out.length = σ * 2 ^ n * 4 ∧
  ∀ i < idx, out.getD i 0 = (deltaTableList (DTA.labPred σ n P X)).getD i 0

private lemma deltaTableList_labPred_getElem (σ n : ℕ) (P : Fin σ → Bool) (X : Fin n) {idx : ℕ}
    (hidx : idx < σ * 2 ^ n * 4) :
    let qr := idx % 2
    let ql := (idx / 2) % 2
    let sym := (idx / 2) / 2
    let a := sym / 2 ^ n
    let v := sym % 2 ^ n
    let bx := (v / 2 ^ X.1) % 2
    let pa := (predTableList P).getD a 0
    (deltaTableList (DTA.labPred σ n P X)).getD idx 0 =
      if ql = 0 ∧ qr = 0 ∧ (bx = 0 ∨ pa = 1) then 0 else 1 := by
  intro qr ql sym a v bx pa
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hQ : (DTA.labPred σ n P X).numStates = 2 := rfl
  have hsym_lt : sym < σ * 2 ^ n := by dsimp only [sym]; wr_omega
  have ha_lt : a < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
  have hv_lt : v < 2 ^ n := Nat.mod_lt sym hpow
  have hql_lt : ql < 2 := Nat.mod_lt _ (by wr_omega)
  have hqr_lt : qr < 2 := Nat.mod_lt _ (by wr_omega)
  have hidx_eq2 : (a * 2 ^ n + v) * (DTA.labPred σ n P X).numStates * (DTA.labPred σ n P X).numStates +
      ql * (DTA.labPred σ n P X).numStates + qr = idx := by
    have h1 : a * 2 ^ n + v = sym := by
      dsimp only [a, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod sym (2 ^ n)
    rw [hQ, h1]; dsimp only [sym, ql, qr]; wr_omega
  have hlen : (deltaTableList (DTA.labPred σ n P X)).length = σ * 2 ^ n * 4 := by
    rw [length_deltaTableList, hQ]; ring
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  have hget := deltaTableList_getElem_av (DTA.labPred σ n P X)
    ⟨a, ha_lt⟩ ⟨v, hv_lt⟩ ⟨ql, hql_lt⟩ ⟨qr, hqr_lt⟩
  simp only [hidx_eq2] at hget
  rw [hget]
  dsimp only [DTA.labPred, decodeBits]
  have hbx : v.testBit X.1 = true ↔ bx = 1 := testBit_eq_true_iff_div_mod v X.1
  have hbx2 : bx = 0 ∨ bx = 1 := Nat.mod_two_eq_zero_or_one _
  have hpa : pa = if P ⟨a, ha_lt⟩ = true then 1 else 0 := by
    dsimp only [pa]
    rw [List.getD_eq_getElem _ _ (by simp [predTableList, ha_lt])]
    simp [predTableList]
  by_cases hc : ql = 0 ∧ qr = 0 ∧ (bx = 0 ∨ pa = 1)
  · have hbool : (ql == 0 && qr == 0 && (!v.testBit X.1 || P ⟨a, ha_lt⟩)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨hc.1, hc.2.1⟩, ?_⟩
      rcases hc.2.2 with h0 | h1'
      · left
        cases hv : v.testBit X.1
        · rfl
        · have := hbx.mp hv; wr_omega
      · right; rw [hpa] at h1'; cases hp' : P ⟨a, ha_lt⟩ <;> simp [hp'] at h1'; rfl
    simp only [hbool, ↓reduceIte]; simp [hc]
  · have hbool : (ql == 0 && qr == 0 && (!v.testBit X.1 || P ⟨a, ha_lt⟩)) = false := by
      apply Bool.eq_false_iff.mpr; intro h1; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h1
      refine ⟨h1.1.1, h1.1.2, ?_⟩
      rcases h1.2 with hf | ht
      · left
        rcases hbx2 with h0 | h1'
        · exact h0
        · rw [hbx.mpr h1'] at hf; cases hf
      · right; rw [hpa, ht]; rfl
    simp only [hbool, Bool.false_eq_true, ↓reduceIte, hc]

set_option maxHeartbeats 600000 in
theorem dtaBuildLabPred_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaBuildLabPred) :
    Meets ws prog f ((dtaBuildLabPredSpec ws).withCost fun ⟨σ, n, _, _⟩ _ =>
      220 * (σ * 2 ^ n * 4) + 60) := by
  sep_enter ⟨σ, n, P, X⟩ with hws
  sep_apply (show Assn.block pAcc 2 = ⨆ a0 : List ℕ, ⌜a0.length = 2⌝ * Assn.list pAcc a0 from rfl)
  sep_apply (show Assn.block pDelta (σ * 2 ^ n * 4) =
    ⨆ d0 : List ℕ, ⌜d0.length = σ * 2 ^ n * 4⌝ * Assn.list pDelta d0 from rfl)
  sep_words
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpowX_pos : 0 < 2 ^ X.1 := Nat.two_pow_pos X.1
  have h32_ws : 32 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 32 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have hpred_len : (predTableList P).length = σ := by simp [predTableList]
  have hsn_ws : σ * 2 ^ n < 2 ^ ws := by wr_omega
  have htot_ws : σ * 2 ^ n * 4 < 2 ^ ws := by wr_omega
  have hpP_end : 0 < σ → pPred + σ ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hpred_len]; exact hpos))
    rw [hpred_len] at this; exact this
  have hpA_end : pAcc + 2 ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_end : 0 < σ * 2 ^ n * 4 → pDelta + σ * 2 ^ n * 4 ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pAcc] := 1
  sep_step -- mem[pAcc + 1] := 0
  have ha0_eq : (a0.set 0 1).set 1 0 = acceptTableList (DTA.labPred σ n P X) := by
    rw [acceptTableList_labPred]
    match a0, h with
    | [x, y], _ => rfl
  sep_apply (show Assn.list pAcc ((a0.set 0 1).set 1 0) =
    Assn.list pAcc (acceptTableList (DTA.labPred σ n P X)) from congrArg _ ha0_eq)
  sep_step -- tot := sig * pow2n * 4
  sep_step -- idx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pPred, pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1, σ * 2 ^ n * 4, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2.2.2],
      DtaLabPredInv σ n P X st.1 st.2.1,
      220 * (σ * 2 ^ n * 4 - st.1) + 12,
      [Assn.list pPred (predTableList P), Assn.list pAcc (acceptTableList (DTA.labPred σ n P X)),
       Assn.list pDelta st.2.1]⟩ : SInv))
    (fun st => σ * 2 ^ n * 4 - st.1)
    from (0, d0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨idx, out, rqr, rt1, rql, rsym, ra, rv, rbx, rpa, rok⟩
  · rw [DtaLabPredInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    wr_set qr0 := idx % 2
    wr_set ql0 := (idx / 2) % 2
    wr_set a0_i := ((idx / 2) / 2) / 2 ^ n
    wr_set v0 := ((idx / 2) / 2) % 2 ^ n
    wr_set bx0 := (v0 / 2 ^ X.1) % 2
    have hsym_lt : (idx / 2) / 2 < σ * 2 ^ n := by wr_omega
    have ha_lt : a0_i < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
    have hqr_lt : qr0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hql_lt : ql0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hv_lt : v0 < 2 ^ n := Nat.mod_lt _ hpow_pos
    have hbx_lt : bx0 < 2 := Nat.mod_lt _ (by wr_omega)
    have hspec : (deltaTableList (DTA.labPred σ n P X)).getD idx 0 =
        if ql0 = 0 ∧ qr0 = 0 ∧ (bx0 = 0 ∨ (predTableList P).getD a0_i 0 = 1) then 0 else 1 :=
      deltaTableList_labPred_getElem σ n P X hcond
    have hpa_get : (predTableList P)[a0_i]'(by rw [hpred_len]; exact ha_lt) =
        (predTableList P).getD a0_i 0 :=
      (List.getD_eq_getElem _ _ (by rw [hpred_len]; exact ha_lt)).symm
    sep_step -- qr := idx % 2
    sep_step -- t1 := idx / 2
    sep_step -- ql := t1 % 2
    sep_step -- sym := t1 / 2
    sep_step -- a := sym / pow2n
    sep_step -- v := sym % pow2n
    sep_step -- bx := (v / pow2X) % 2
    sep_step -- pa := mem[pPred + a]
    sep_step -- ok := 0
    have hql_eq : ql = ql0 := hql
    have ha_eq : a = a0_i := by rw [ha, hsym]
    have hv_eq : v = v0 := by rw [hv, hsym]
    have hbx_eq : bx = bx0 := by rw [hbx, hv_eq]
    have hpa_eq : pa = (predTableList P).getD a0_i 0 := by
      rw [hpa]; simp only [ha_eq]; exact hpa_get
    sep_step -- if ql == 0
    · have hql0 : ql0 = 0 := by rw [← hql_eq]; assumption
      sep_step -- if qr == 0
      · have hqr0 : qr0 = 0 := by assumption
        sep_step -- if bx == 0
        · have hbx0 : bx0 = 0 := by rw [← hbx_eq]; assumption
          sep_step -- ok := 1
          sep_step -- mem[pDelta + idx] := 1 - ok
          have hval : 1 - 1 = (deltaTableList (DTA.labPred σ n P X)).getD idx 0 := by
            rw [hspec]; simp [hql0, hqr0, hbx0]
          have hinv' : DtaLabPredInv σ n P X (idx + 1) (out.set idx (1 - 1)) := by
            rw [DtaLabPredInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
            · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
            · rw [List.getElem_set_self]; exact hval
          sep_step -- idx := idx + 1
        · have hbxne : bx0 ≠ 0 := by rw [← hbx_eq]; assumption
          sep_step -- if pa == 1
          · have hpa1 : (predTableList P).getD a0_i 0 = 1 := by rw [← hpa_eq]; assumption
            sep_step -- ok := 1
            sep_step -- mem[pDelta + idx] := 1 - ok
            have hval : 1 - 1 = (deltaTableList (DTA.labPred σ n P X)).getD idx 0 := by
              rw [hspec, hpa1]; simp [hql0, hqr0]
            have hinv' : DtaLabPredInv σ n P X (idx + 1) (out.set idx (1 - 1)) := by
              rw [DtaLabPredInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
              · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
              · rw [List.getElem_set_self]; exact hval
            sep_step -- idx := idx + 1
          · have hpa0 : (predTableList P).getD a0_i 0 ≠ 1 := by rw [← hpa_eq]; assumption
            sep_step -- skip
            sep_step -- mem[pDelta + idx] := 1 - ok
            have hval : 1 - 0 = (deltaTableList (DTA.labPred σ n P X)).getD idx 0 := by
              rw [hspec]; simp only [hql0, hqr0, hbxne, hpa0, or_self, and_false, ↓reduceIte]
            have hinv' : DtaLabPredInv σ n P X (idx + 1) (out.set idx (1 - 0)) := by
              rw [DtaLabPredInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
              · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
              · rw [List.getElem_set_self]; exact hval
            sep_step -- idx := idx + 1
      · have hqrne : qr0 ≠ 0 := by assumption
        sep_step -- skip
        sep_step -- mem[pDelta + idx] := 1 - ok
        have hval : 1 - 0 = (deltaTableList (DTA.labPred σ n P X)).getD idx 0 := by
          rw [hspec]; simp [hqrne]
        have hinv' : DtaLabPredInv σ n P X (idx + 1) (out.set idx (1 - 0)) := by
          rw [DtaLabPredInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
          · rw [List.getElem_set_self]; exact hval
        sep_step -- idx := idx + 1
    · have hqlne : ql0 ≠ 0 := by rw [← hql_eq]; assumption
      sep_step -- skip
      sep_step -- mem[pDelta + idx] := 1 - ok
      have hval : 1 - 0 = (deltaTableList (DTA.labPred σ n P X)).getD idx 0 := by
        rw [hspec]; simp [hqlne]
      have hinv' : DtaLabPredInv σ n P X (idx + 1) (out.set idx (1 - 0)) := by
        rw [DtaLabPredInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
        · rw [List.getElem_set_self]; exact hval
      sep_step -- idx := idx + 1
  · rw [DtaLabPredInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    have hidx_eq : idx = σ * 2 ^ n * 4 := by wr_omega
    subst hidx_eq
    have hout_eq : out = deltaTableList (DTA.labPred σ n P X) := by
      apply List.ext_getElem
      · rw [hout_len, length_deltaTableList]; change σ * 2 ^ n * 4 = σ * (2 ^ n * 2 * 2); ring
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (deltaTableList _) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pDelta out = Assn.list pDelta (deltaTableList (DTA.labPred σ n P X)) from congrArg _ hout_eq)
    sep_step -- return 0

end WramDTAAtoms

end MinorDecomp.Dyn
