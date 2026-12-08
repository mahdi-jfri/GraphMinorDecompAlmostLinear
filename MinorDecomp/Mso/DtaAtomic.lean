module

public import MinorDecomp.Mso.RpnSpec
public import MinorDecomp.Mso.WramAutomataDP
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime Word-RAM atomic DTA builders (`DtaAtomic`)

This file implements parameter-free deterministic Word-RAM procedures that materialize the exact
transition and acceptance tables (`deltaTableList A` and `acceptTableList A`) for every atomic
automaton in the RPN compiler (`DTA.bot`, `DTA.sub`, `DTA.labPred`, `DTA.isSingleton`,
`DTA.childRel`), together with integer power helpers (`pow2Proc`, `pow3Proc`) and the label-class
predicate evaluator (`evalPredWram`, `fillPredArr`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Shared table-layout and bit-extraction helpers -/

theorem deltaTableList_decomp_lt {σ nv Q idx : ℕ} (hQ : 0 < Q)
    (hidx : idx < σ * (2 ^ nv * Q * Q)) :
    let tot := 2 ^ nv * Q * Q
    let a := idx / tot
    let rem1 := idx % tot
    let v := rem1 / (Q * Q)
    let rem2 := rem1 % (Q * Q)
    let ql := rem2 / Q
    let qr := rem2 % Q
    a < σ ∧ v < 2 ^ nv ∧ ql < Q ∧ qr < Q := by
  intro tot a rem1 v rem2 ql qr
  have hV : 0 < 2 ^ nv := Nat.two_pow_pos nv
  have hQQ : 0 < Q * Q := Nat.mul_pos hQ hQ
  have htot : 0 < tot := Nat.mul_pos (Nat.mul_pos hV hQ) hQ
  have ha : a < σ := by
    apply Nat.div_lt_of_lt_mul
    have hidx' : idx < tot * σ := by simpa [tot, Nat.mul_comm] using hidx
    exact hidx'
  have hrem1' : rem1 < (Q * Q) * 2 ^ nv :=
    (Nat.mod_lt idx htot).trans_eq (by simp only [tot]; ring)
  have hv : v < 2 ^ nv := Nat.div_lt_of_lt_mul hrem1'
  have hrem2 : rem2 < Q * Q := Nat.mod_lt rem1 hQQ
  have hql : ql < Q := Nat.div_lt_of_lt_mul hrem2
  have hqr : qr < Q := Nat.mod_lt rem2 hQ
  exact ⟨ha, hv, hql, hqr⟩

theorem deltaTableList_getElem_decomp {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool)))
    (idx : ℕ) (hidx : idx < σ * (2 ^ nv * A.numStates * A.numStates))
    (ha : idx / (2 ^ nv * A.numStates * A.numStates) < σ)
    (hv : (idx % (2 ^ nv * A.numStates * A.numStates)) / (A.numStates * A.numStates) < 2 ^ nv)
    (hql : ((idx % (2 ^ nv * A.numStates * A.numStates)) % (A.numStates * A.numStates)) / A.numStates < A.numStates)
    (hqr : ((idx % (2 ^ nv * A.numStates * A.numStates)) % (A.numStates * A.numStates)) % A.numStates < A.numStates) :
    (deltaTableList A)[idx]'(by rw [length_deltaTableList]; exact hidx) =
      (A.delta
        (⟨idx / (2 ^ nv * A.numStates * A.numStates), ha⟩,
          decodeBits nv ⟨(idx % (2 ^ nv * A.numStates * A.numStates)) / (A.numStates * A.numStates), hv⟩)
        ⟨((idx % (2 ^ nv * A.numStates * A.numStates)) % (A.numStates * A.numStates)) / A.numStates, hql⟩
        ⟨((idx % (2 ^ nv * A.numStates * A.numStates)) % (A.numStates * A.numStates)) % A.numStates, hqr⟩).1 := by
  wr_set Q := A.numStates
  wr_set tot := 2 ^ nv * Q * Q
  wr_set a := idx / tot
  wr_set rem1 := idx % tot
  wr_set v := rem1 / (Q * Q)
  wr_set rem2 := rem1 % (Q * Q)
  wr_set ql := rem2 / Q
  wr_set qr := rem2 % Q
  have hidx_eq : a * tot + ((v * Q + ql) * Q + qr) = idx := by
    have h1 : tot * a + rem1 = idx := Nat.div_add_mod idx tot
    have h2 : (Q * Q) * v + rem2 = rem1 := Nat.div_add_mod rem1 (Q * Q)
    have h3 : Q * ql + qr = rem2 := Nat.div_add_mod rem2 Q
    have h4 : (v * Q + ql) * Q + qr = (Q * Q) * v + (Q * ql + qr) := by ring
    rw [h4, h3, h2, Nat.mul_comm a tot, h1]
  have hg := getElem_deltaTableList A ⟨a, ha⟩ ⟨v, hv⟩ ⟨ql, hql⟩ ⟨qr, hqr⟩
  have hidx_eq' : a * (2 ^ nv * A.numStates * A.numStates) + ((v * A.numStates + ql) * A.numStates + qr) = idx := hidx_eq
  simpa only [hidx_eq'] using hg

theorem list_set_prefix_getD {buf tgt : List ℕ} {idx val : ℕ}
    (hlen : buf.length = tgt.length) (hidx : idx < tgt.length)
    (hprev : ∀ j < idx, buf.getD j 0 = tgt.getD j 0)
    (hval : val = tgt[idx]'hidx) :
    ∀ j < idx + 1, (buf.set idx val).getD j 0 = tgt.getD j 0 := by
  intro j hj
  have hj_buf : j < (buf.set idx val).length := by simp; wr_omega
  have hj_tgt : j < tgt.length := by wr_omega
  rw [List.getD_eq_getElem _ _ hj_buf, List.getD_eq_getElem _ _ hj_tgt]
  by_cases hje : j = idx
  · subst hje
    rw [List.getElem_set_self (by wr_omega), hval]
  · rw [List.getElem_set_ne (Ne.symm hje)]
    have hp := hprev j (by wr_omega)
    rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj_tgt] at hp

theorem list_eq_of_forall_getD {buf tgt : List ℕ}
    (hlen : buf.length = tgt.length)
    (hall : ∀ j < tgt.length, buf.getD j 0 = tgt.getD j 0) :
    buf = tgt :=
  List.ext_getElem hlen fun i hi _ => by
    have h := hall i (by wr_omega)
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by wr_omega)] at h

theorem shr_and_one_eq_testBit (v X : ℕ) :
    ((v >>> X) &&& 1) = if v.testBit X then 1 else 0 := by
  have hlt : ((v >>> X) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by wr_omega)
  have hiff : ((v >>> X) &&& 1 = 1) ↔ v.testBit X = true := by
    rw [Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    cases h : (v / 2 ^ X) % 2 with
    | zero => simp [h]
    | succ k =>
      have hk : k = 0 := by have := Nat.mod_lt (v / 2 ^ X) (by wr_omega : 0 < 2); wr_omega
      subst hk; simp [h]
  cases hb : v.testBit X
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : ((v >>> X) &&& 1) ≠ 1 := fun h => by rw [hiff.mp h] at hb; cases hb
    wr_omega
  · simp only [↓reduceIte]
    exact hiff.mpr hb

theorem free_split_delta_acc (out deltaLen Q : ℕ) :
    Assn.free out (deltaLen + Q) ≤
      Assn.list out (List.replicate deltaLen 0) *
      Assn.list (out + deltaLen) (List.replicate Q 0) * Assn.gc := by
  rw [Assn.free_add']
  exact Assn.le_mul_gc _

/-! ## 2. Integer power procedures (`pow2Proc`, `pow3Proc`) -/

/-- Compute `2 ^ n` deterministically in `O(n)` steps. -/
wram_def pow2Proc (n) {
  r := 1
  for i in 0 .. n {
    r := r + r
  }
  return r
}

def pow2Spec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ 2 ^ n < 2 ^ w ∧ 10 < 2 ^ w⌝ * $ ((30 * n + 30 : ℕ) : ℤ)
  post := fun n args v =>
    ⌜args = [n] ∧ v = 2 ^ n⌝

theorem pow2Proc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pow2Proc) :
    Meets w p f (pow2Spec w) := by
  sep_enter n with h2n hw10
  dsimp only [pow2Spec] at *
  have hn_lt : n < 2 ^ w := lt_trans Nat.lt_two_pow_self h2n
  sep_words
  sep_step
  sep_for (fun i (r : ℕ) =>
    ⟨[n, r, i], i ≤ n ∧ r = 2 ^ i, 20 * (n - i) + 12, []⟩)
    with r
  · subst r
    have h2i : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ]; wr_omega
    have h2i1_lt : 2 ^ (i + 1) < 2 ^ w :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) h2n
    sep_step
  · subst r
    sep_run

/-- Compute `3 ^ n` deterministically in `O(n)` steps. -/
wram_def pow3Proc (n) {
  r := 1
  for i in 0 .. n {
    r := 3 * r
  }
  return r
}

def pow3Spec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ 3 ^ n < 2 ^ w ∧ 10 < 2 ^ w⌝ * $ ((30 * n + 30 : ℕ) : ℤ)
  post := fun n args v =>
    ⌜args = [n] ∧ v = 3 ^ n⌝

theorem pow3Proc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pow3Proc) :
    Meets w p f (pow3Spec w) := by
  sep_enter n with h3n hw10
  dsimp only [pow3Spec] at *
  have hn_lt : n < 2 ^ w :=
    lt_trans (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by wr_omega) n)) h3n
  sep_words
  sep_step
  sep_for (fun i (r : ℕ) =>
    ⟨[n, r, i], i ≤ n ∧ r = 3 ^ i, 20 * (n - i) + 12, []⟩)
    with r
  · subst r
    have h3i : 3 * 3 ^ i = 3 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3i1_lt : 3 ^ (i + 1) < 2 ^ w :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) h3n
    sep_step
  · subst r
    sep_run

/-! ## 3. Label-class predicate evaluator (`evalPredWram`, `fillPredArr`) -/

/-- Valid parameter side condition matching `RpnInstr.Valid` for `predId ∈ {0, …, 9}`. -/
def PredParamOk (k lv le predId param : ℕ) : Prop :=
  predId < 10 ∧
  ((predId = 1 ∨ predId = 6 ∨ predId = 8) → param < k + 1) ∧
  (predId = 7 → param < lv) ∧
  (predId = 9 → param < le)

/-- Evaluate `evalPred k lv le predId param ⟨a, _⟩` as `0` or `1`. -/
wram_def evalPredWram (k1, lv, le, glueCode, vStart, eStart, p3, predId, param, a) {
  if predId == 0 {
    if a < glueCode { return 1 } else { return 0 }
  } else {
    if predId == 1 {
      if a < glueCode {
        if (a / p3) % 3 == 1 { return 1 } else { return 0 }
      } else { return 0 }
    } else {
      if predId == 2 {
        if a == glueCode { return 1 } else { return 0 }
      } else {
        if predId == 3 {
          if glueCode < a {
            if a < eStart { return 1 } else { return 0 }
          } else { return 0 }
        } else {
          if predId == 4 {
            if a < eStart { return 0 } else { return 1 }
          } else {
            if predId == 5 {
              if glueCode < a { return 1 } else { return 0 }
            } else {
              if predId == 6 {
                lo := vStart + param * lv
                hi := lo + lv
                if a < lo { return 0 } else {
                  if a < hi { return 1 } else { return 0 }
                }
              } else {
                if predId == 7 {
                  if glueCode < a {
                    if a < eStart {
                      if (a - vStart) % lv == param { return 1 } else { return 0 }
                    } else { return 0 }
                  } else { return 0 }
                } else {
                  if predId == 8 {
                    if a < eStart { return 0 } else {
                      off := (a - eStart) / le
                      if off / k1 == param { return 1 } else {
                        if off % k1 == param { return 1 } else { return 0 }
                      }
                    }
                  } else {
                    if a < eStart { return 0 } else {
                      if (a - eStart) % le == param { return 1 } else { return 0 }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}

def evalPredWramSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (k, lv, le, p3, predId, param, a) args =>
    let glueCode := 3 ^ (k + 1)
    let vStart := glueCode + 1
    let eStart := vStart + (k + 1) * lv
    ⌜args = [k + 1, lv, le, glueCode, vStart, eStart, p3, predId, param, a] ∧
      a < treeAlphabetSize k lv le ∧
      PredParamOk k lv le predId param ∧
      (predId = 1 → p3 = 3 ^ param) ∧
      p3 < 2 ^ w ∧ param < 2 ^ w ∧
      treeAlphabetSize k lv le < 2 ^ w ∧
      100 < 2 ^ w⌝ *
    $ (120 : ℤ)
  post := fun (k, lv, le, p3, predId, param, a) args v =>
    let glueCode := 3 ^ (k + 1)
    let vStart := glueCode + 1
    let eStart := vStart + (k + 1) * lv
    ⌜args = [k + 1, lv, le, glueCode, vStart, eStart, p3, predId, param, a] ∧
      ∀ ha : a < treeAlphabetSize k lv le,
        v = if evalPred k lv le predId param ⟨a, ha⟩ then 1 else 0⌝

theorem evalPredWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some evalPredWram) :
    Meets w p f (evalPredWramSpec w) := by
  sep_enter ⟨k, lv, le, p3, predId, param, a⟩ with ha hok hp3 hp3w hparamw hsigw hw100
  dsimp only [evalPredWramSpec] at *
  rcases hok with ⟨hpred_lt, h168, h7, h9⟩
  have hsig_def : treeAlphabetSize k lv le = 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le := rfl
  have hk1_lt : k + 1 < 2 ^ w := by
    have h1 : k + 1 < 3 ^ (k + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by wr_omega) (k + 1))
    wr_omega
  have ha_lt_w : a < 2 ^ w := lt_trans ha hsigw
  sep_words
  rcases (show predId = 0 ∨ predId = 1 ∨ predId = 2 ∨ predId = 3 ∨ predId = 4 ∨
      predId = 5 ∨ predId = 6 ∨ predId = 7 ∨ predId = 8 ∨ predId = 9 by wr_omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- predId = 0
    sep_step; sep_step
    · sep_run; intro _; simp [evalPred, isBagCode, hcond_1]
    · sep_run; intro _; simp [evalPred, isBagCode, hcond_1]
  · -- predId = 1
    have hp3_eq : p3 = 3 ^ param := hp3 rfl
    have hp3_pos : 0 < p3 := by rw [hp3_eq]; exact Nat.pow_pos (by wr_omega)
    sep_step; sep_step; sep_step
    · sep_step
      · sep_run; intro _; simp [evalPred, getTrit, ← hp3_eq, hcond_2, hcond_3]
      · sep_run; intro _; simp [evalPred, getTrit, ← hp3_eq, hcond_2, hcond_3]
    · sep_run; intro _; simp [evalPred, hcond_2]
  · -- predId = 2
    sep_step; sep_step; sep_step; sep_step
    · sep_run; intro _; simp [evalPred, isGlueCode, hcond_3]
    · sep_run; intro _; simp [evalPred, isGlueCode, hcond_3]
  · -- predId = 3
    sep_step; sep_step; sep_step; sep_step; sep_step
    · sep_step
      · sep_run; intro _; simp [evalPred, isVertCode]; wr_omega
      · sep_run; intro _; simp [evalPred, isVertCode]; wr_omega
    · sep_run; intro _; simp [evalPred, isVertCode]; wr_omega
  · -- predId = 4
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    · sep_run; intro _; simp [evalPred, isEdgeCode]; wr_omega
    · sep_run; intro _; simp [evalPred, isEdgeCode]; wr_omega
  · -- predId = 5
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    · sep_run
      intro _; simp only [evalPred, isAttachCode, isVertCode, isEdgeCode]; split_ifs with h <;> simp_all; wr_omega
    · sep_run
      intro _; simp only [evalPred, isAttachCode, isVertCode, isEdgeCode]; split_ifs with h <;> simp_all; wr_omega
  · -- predId = 6
    have hp_lt : param < k + 1 := h168 (Or.inr (Or.inl rfl))
    have hhi_le : 3 ^ (k + 1) + 1 + param * lv + lv ≤ 3 ^ (k + 1) + 1 + (k + 1) * lv := by
      have : (param + 1) * lv ≤ (k + 1) * lv := Nat.mul_le_mul_right lv (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hmul_eq : 3 ^ (k + 1) + 1 + param * lv + lv = 3 ^ (k + 1) + 1 + (param + 1) * lv := by
      rw [Nat.add_mul, Nat.one_mul]; wr_omega
    have hplv_lt : param * lv < 2 ^ w := by
      have h1 : param * lv ≤ (k + 1) * lv := Nat.mul_le_mul_right lv (by wr_omega)
      have h2 : (k + 1) * lv ≤ treeAlphabetSize k lv le := by rw [hsig_def]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      exact lt_of_le_of_lt (le_trans h1 h2) hsigw
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step
    · sep_run; intro _; simp [evalPred]; wr_omega
    · sep_step
      · sep_run; intro _; simp [evalPred]; wr_omega
      · sep_run; intro _; simp [evalPred]; wr_omega
  · -- predId = 7
    have hlv_pos : 0 < lv := by have := h7 rfl; wr_omega
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step
    · sep_step
      · sep_step
        · sep_run; intro _; simp [evalPred, isVertCode, hcond_10]; wr_omega
        · sep_run; intro _; simp [evalPred, isVertCode, hcond_10]
      · sep_run; intro _; simp [evalPred, isVertCode]; wr_omega
    · sep_run; intro _; simp [evalPred, isVertCode]; wr_omega
  · -- predId = 8
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step
    · sep_run; intro _; simp [evalPred, isEdgeCode]; wr_omega
    · have hle_pos : 0 < le := by
        by_contra h0; have : le = 0 := by wr_omega
        subst this; simp [treeAlphabetSize] at ha; wr_omega
      have hge : 3 ^ (k + 1) + 1 + (k + 1) * lv ≤ a := by wr_omega
      sep_step
      subst off
      sep_step
      · sep_run; intro _; simp [evalPred, isEdgeCode, hge, hcond_10]
      · sep_step
        · sep_run; intro _; simp [evalPred, isEdgeCode, hge, hcond_11]
        · sep_run; intro _; simp [evalPred, isEdgeCode, hge, hcond_10, hcond_11]
  · -- predId = 9
    have hle_pos : 0 < le := by have := h9 rfl; wr_omega
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step
    · sep_run; intro _; simp [evalPred, isEdgeCode]; wr_omega
    · sep_step
      · sep_run; intro _; simp [evalPred, isEdgeCode, hcond_10]; wr_omega
      · sep_run; intro _; simp [evalPred, isEdgeCode, hcond_10]

/-- Fill `predBuf[0..σ-1]` with `if evalPred k lv le predId param a then 1 else 0`. -/
wram_def fillPredArr (pow3P evalP : ℕ) (k, lv, le, glueCode, predId, param, predBuf) {
  k1 := k + 1
  vStart := glueCode + 1
  eStart := vStart + k1 * lv
  sigma := eStart + k1 * k1 * le
  p3 := 1
  if predId == 1 {
    p3 := pow3P(param)
  }
  for a in 0 .. sigma {
    val := evalP(k1, lv, le, glueCode, vStart, eStart, p3, predId, param, a)
    mem[predBuf + a] := val
  }
  return 0
}

/-- Target list of `0/1` values for `evalPred k lv le predId param`. -/
def predArrList (k lv le predId param : ℕ) : List ℕ :=
  (List.finRange (treeAlphabetSize k lv le)).map fun a =>
    if evalPred k lv le predId param a then 1 else 0

theorem length_predArrList (k lv le predId param : ℕ) :
    (predArrList k lv le predId param).length = treeAlphabetSize k lv le := by
  simp [predArrList]

theorem getElem_predArrList (k lv le predId param a : ℕ) (ha : a < treeAlphabetSize k lv le) :
    (predArrList k lv le predId param)[a]'(by rw [length_predArrList]; exact ha) =
      if evalPred k lv le predId param ⟨a, ha⟩ then 1 else 0 := by
  simp [predArrList]

def fillPredArrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (k, lv, le, predId, param, oldBuf) args =>
    ⨆ predBuf : ℕ,
      ⌜args = [k, lv, le, 3 ^ (k + 1), predId, param, predBuf] ∧
        oldBuf.length = treeAlphabetSize k lv le ∧
        PredParamOk k lv le predId param ∧
        param < 2 ^ w ∧
        predBuf + treeAlphabetSize k lv le < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list predBuf oldBuf *
      $ ((180 * treeAlphabetSize k lv le + 40 * k + 150 : ℕ) : ℤ)
  post := fun (k, lv, le, predId, param, _oldBuf) args v =>
    ⨆ predBuf : ℕ,
      ⌜args = [k, lv, le, 3 ^ (k + 1), predId, param, predBuf] ∧ v = 0⌝ *
      Assn.list predBuf (predArrList k lv le predId param)

private theorem sq_succ_lt_three_pow_succ (k : ℕ) : (k + 1) * (k + 1) < 3 ^ (k + 1) := by
  match k with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have ih := sq_succ_lt_three_pow_succ (k + 1)
    have h1 : (k + 3) * (k + 3) ≤ 3 * ((k + 2) * (k + 2)) := by wr_nlinarith
    have h2 : 3 * ((k + 2) * (k + 2)) < 3 * 3 ^ (k + 2) := Nat.mul_lt_mul_of_pos_left ih (by wr_omega)
    have h3 : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    calc (k + 2 + 1) * (k + 2 + 1) = (k + 3) * (k + 3) := rfl
      _ ≤ 3 * ((k + 2) * (k + 2)) := h1
      _ < 3 * 3 ^ (k + 2) := h2
      _ = 3 ^ (k + 3) := h3.symm

theorem fillPredArr_meets {w : ℕ} {p : Program} {f pow3P evalP : ℕ}
    (hp : p.procs[f]? = some (fillPredArr pow3P evalP))
    (hpow3 : Meets w p pow3P (pow3Spec w))
    (heval : Meets w p evalP (evalPredWramSpec w)) :
    Meets w p f (fillPredArrSpec w) := by
  sep_enter ⟨k, lv, le, predId, param, oldBuf⟩ with hold_len hok hparamw hbufw hw100
  dsimp only [fillPredArrSpec] at *
  wr_set σ := treeAlphabetSize k lv le
  have hsig_def : σ = 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le := rfl
  have hsig_w : σ < 2 ^ w := by wr_omega
  have h3k1_w : 3 ^ (k + 1) < 2 ^ w := by wr_omega
  have hk1_w : k + 1 < 2 ^ w :=
    lt_trans (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by wr_omega) (k + 1))) h3k1_w
  have hk1lv_w : (k + 1) * lv < 2 ^ w := by
    have : (k + 1) * lv ≤ σ := by rw [hsig_def]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    exact lt_of_le_of_lt this hsig_w
  have hk1le_w : (k + 1) * (k + 1) * le < 2 ^ w := by
    have : (k + 1) * (k + 1) * le ≤ σ := by rw [hsig_def]; exact Nat.le_add_left _ _
    exact lt_of_le_of_lt this hsig_w
  have hk1sq_w : (k + 1) * (k + 1) < 2 ^ w := lt_trans (sq_succ_lt_three_pow_succ k) h3k1_w
  have hlen_tgt : (predArrList k lv le predId param).length = σ := length_predArrList ..
  sep_words
  sep_step -- k1 := k + 1
  sep_step -- vStart := glueCode + 1
  subst vStart
  sep_step -- eStart := vStart + k1 * lv
  subst eStart
  sep_step -- sigma := eStart + k1 * k1 * le
  have hsigma_eq : sigma = σ := by rw [hsigma, hsig_def]
  subst sigma
  sep_step -- p3 := 1
  sep_step -- if predId == 1
  · -- predId = 1
    have hp_lt : param < k + 1 := hok.2.1 (Or.inl hcond)
    have h3p_lt : 3 ^ param < 2 ^ w :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) h3k1_w
    sep_step from param
    sep_for (fun a (st : List ℕ × ℕ) =>
      ⟨[k, lv, le, 3 ^ (k + 1), predId, param, predBuf, k + 1, 3 ^ (k + 1) + 1,
        3 ^ (k + 1) + 1 + (k + 1) * lv, σ, 3 ^ param, a, st.2],
        a ≤ σ ∧ st.1.length = σ ∧
        ∀ j < a, st.1.getD j 0 = (predArrList k lv le predId param).getD j 0,
        160 * (σ - a) + 25,
        [Assn.list predBuf st.1]⟩)
      with ⟨buf, val0⟩
    · have ha_lt : a < treeAlphabetSize k lv le := by wr_omega
      sep_step from (k, lv, le, 3 ^ param, predId, param, a)
      sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [h ha_lt, getElem_predArrList])
    · have hbuf_eq : buf = predArrList k lv le predId param :=
        list_eq_of_forall_getD (by wr_omega) (by rw [hlen_tgt]; exact hinv_2)
      subst hbuf_eq
      sep_run
  · -- predId ≠ 1
    sep_step -- skip ;; for
    sep_for (fun a (st : List ℕ × ℕ) =>
      ⟨[k, lv, le, 3 ^ (k + 1), predId, param, predBuf, k + 1, 3 ^ (k + 1) + 1,
        3 ^ (k + 1) + 1 + (k + 1) * lv, σ, 1, a, st.2],
        a ≤ σ ∧ st.1.length = σ ∧
        ∀ j < a, st.1.getD j 0 = (predArrList k lv le predId param).getD j 0,
        160 * (σ - a) + 25,
        [Assn.list predBuf st.1]⟩)
      with ⟨buf, val0⟩
    · have ha_lt : a < treeAlphabetSize k lv le := by wr_omega
      sep_step from (k, lv, le, 1, predId, param, a)
      sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [h ha_lt, getElem_predArrList])
    · have hbuf_eq : buf = predArrList k lv le predId param :=
        list_eq_of_forall_getD (by wr_omega) (by rw [hlen_tgt]; exact hinv_2)
      subst hbuf_eq
      sep_run

/-! ## 4. Atomic DTA table builders -/

/-- Build `DTA.bot` (`Q = 1`, `init = 0`) at `out`. -/
wram_def dtaBotWram (sigma, V, out) {
  deltaLen := sigma * V
  for idx in 0 .. deltaLen {
    mem[out + idx] := 0
  }
  mem[out + deltaLen] := 0
  return 0
}

def dtaBotSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (σ, nv) args =>
    let deltaLen := σ * (2 ^ nv * 1 * 1)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, out] ∧
        out + deltaLen + 1 < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.free out (deltaLen + 1) *
      $ ((40 * deltaLen + 80 : ℕ) : ℤ)
  post := fun (σ, nv) args v =>
    let A := DTA.bot (Fin σ × (Fin nv → Bool))
    let deltaLen := σ * (2 ^ nv * 1 * 1)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, out] ∧ v = 0⌝ *
      Assn.list out (deltaTableList A) *
      Assn.list (out + deltaLen) (acceptTableList A)

theorem dtaBotWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dtaBotWram) :
    Meets w p f (dtaBotSpec w) := by
  sep_enter ⟨σ, nv⟩ with houtw hw10
  dsimp only [dtaBotSpec] at *
  wr_set A := DTA.bot (Fin σ × (Fin nv → Bool))
  wr_set deltaLen := σ * (2 ^ nv * 1 * 1)
  have hdt_len : (deltaTableList A).length = deltaLen := by
    simpa [A, DTA.bot, deltaLen] using length_deltaTableList A
  have hdt_zero : ∀ j (hj : j < deltaLen), (deltaTableList A)[j]'(by wr_omega) = 0 := by
    intro j hj
    obtain ⟨ha, hv, hql, hqr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := 1) (by wr_omega) hj
    rw [deltaTableList_getElem_decomp A j hj ha hv hql hqr]; rfl
  have hacc_eq : acceptTableList A = [0] := by simp [acceptTableList, A, DTA.bot]
  have hdl_eq : σ * 2 ^ nv = deltaLen := by simp [deltaLen]
  sep_words
  sep_apply free_split_delta_acc out deltaLen 1
  sep_step
  rw [hdl_eq] at hdeltaLen_1; subst deltaLen_1
  sep_for (fun idx (buf : List ℕ) =>
    ⟨[σ, 2 ^ nv, out, deltaLen, idx],
      idx ≤ deltaLen ∧ buf.length = deltaLen ∧
      ∀ j < idx, buf.getD j 0 = (deltaTableList A).getD j 0,
      30 * (deltaLen - idx) + 30,
      [Assn.list out buf, Assn.list (out + deltaLen) (List.replicate 1 0)]⟩)
    with buf
  · sep_step
    exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (hdt_zero idx hhi).symm
  · have hbuf_eq : buf = deltaTableList A :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdt_len] using hinv_2)
    subst hbuf_eq
    sep_step
    rw [hacc_eq]
    sep_run

/-- Build `DTA.sub σ nv X Y` (`Q = 2`, `init = 0`) at `out`. -/
wram_def dtaSubWram (sigma, V, X, Y, out) {
  tot := 4 * V
  deltaLen := sigma * tot
  for idx in 0 .. deltaLen {
    rem1 := idx % tot
    v := rem1 / 4
    rem2 := rem1 % 4
    ql := rem2 / 2
    qr := rem2 % 2
    bx := (v >>> X) &&& 1
    byy := (v >>> Y) &&& 1
    bad := ql + qr + bx * (1 - byy)
    val := 1
    if bad == 0 { val := 0 }
    mem[out + idx] := val
  }
  mem[out + deltaLen] := 1
  mem[out + deltaLen + 1] := 0
  return 0
}

def dtaSubSpec (w : ℕ) : Spec (Σ _σ nv : ℕ, Fin nv × Fin nv) where
  pre := fun ⟨σ, nv, X, Y⟩ args =>
    let deltaLen := σ * (2 ^ nv * 2 * 2)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, X.1, Y.1, out] ∧
        0 < σ ∧
        out + deltaLen + 2 < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.free out (deltaLen + 2) *
      $ ((140 * deltaLen + 100 : ℕ) : ℤ)
  post := fun ⟨σ, nv, X, Y⟩ args v =>
    let A := DTA.sub σ nv X Y
    let deltaLen := σ * (2 ^ nv * 2 * 2)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, X.1, Y.1, out] ∧ v = 0⌝ *
      Assn.list out (deltaTableList A) *
      Assn.list (out + deltaLen) (acceptTableList A)

theorem dtaSubWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dtaSubWram) :
    Meets w p f (dtaSubSpec w) := by
  sep_enter ⟨σ, nv, X, Y⟩ with hσ houtw hw10
  dsimp only [dtaSubSpec] at *
  wr_set A := DTA.sub σ nv X Y
  wr_set tot := 2 ^ nv * 2 * 2
  wr_set deltaLen := σ * tot
  have hdt_len : (deltaTableList A).length = deltaLen := by
    simpa [A, DTA.sub, tot, deltaLen] using length_deltaTableList A
  have hacc_eq : acceptTableList A = [1, 0] := by simp [acceptTableList, A, DTA.sub, List.finRange]
  have htot_eq : 4 * 2 ^ nv = tot := by wr_omega
  have htot_pos : 0 < tot := by have := Nat.two_pow_pos nv; wr_omega
  have htot_lt : tot < 2 ^ w := by
    have : tot ≤ deltaLen := Nat.le_mul_of_pos_left tot hσ; wr_omega
  sep_words
  sep_apply free_split_delta_acc out deltaLen 2
  sep_step; rw [htot_eq] at htot_1; subst tot_1
  sep_step
  sep_for (fun idx (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[σ, 2 ^ nv, X.1, Y.1, out, tot, deltaLen, idx,
      st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      idx ≤ deltaLen ∧ st.1.length = deltaLen ∧
      ∀ j < idx, st.1.getD j 0 = (deltaTableList A).getD j 0,
      125 * (deltaLen - idx) + 40,
      [Assn.list out st.1, Assn.list (out + deltaLen) (List.replicate 2 0)]⟩)
    with ⟨buf, r1, v0, r2, ql0, qr0, bx0, by0, bad0, val0⟩
  · obtain ⟨ha, hv, hql, hqr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := 2) (by wr_omega) hhi
    have hdt_at := deltaTableList_getElem_decomp A idx hhi ha hv hql hqr
    wr_set rem1 := idx % tot
    wr_set v := rem1 / 4
    wr_set rem2 := rem1 % 4
    wr_set ql := rem2 / 2
    wr_set qr := rem2 % 2
    have hbx := shr_and_one_eq_testBit v X.1
    have hby := shr_and_one_eq_testBit v Y.1
    have hsub_val : (deltaTableList A)[idx]'(by wr_omega) =
        if ql + qr + ((v >>> X.1) &&& 1) * (1 - ((v >>> Y.1) &&& 1)) = 0 then 0 else 1 := by
      rw [hdt_at, hbx, hby]
      change (if (ql == 0 && qr == 0 && (!v.testBit X.1 || v.testBit Y.1)) = true then (⟨0, by wr_omega⟩ : Fin 2)
        else ⟨1, by wr_omega⟩).1 = _
      cases hx : v.testBit X.1 <;> cases hy : v.testBit Y.1 <;>
        rcases (show ql = 0 ∨ ql = 1 by wr_omega) with hq1 | hq1 <;>
        rcases (show qr = 0 ∨ qr = 1 by wr_omega) with hq2 | hq2 <;> simp [hq1, hq2]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hbx_eq : bx = (v >>> X.1) &&& 1 := by rw [hbx_1, hv_1]
    have hby_eq : byy = (v >>> Y.1) &&& 1 := by rw [hbyy, hv_1]
    have hql_eq : rem2_1 / 2 = ql := by rw [hrem2_1]
    have hqr_eq : rem2_1 % 2 = qr := by rw [hrem2_1]
    subst hbx_eq; subst hby_eq
    have hby_le1 : ((v >>> Y.1) &&& 1) ≤ 1 := by rw [hby]; split_ifs <;> wr_omega
    have hbx_le1 : ((v >>> X.1) &&& 1) ≤ 1 := by rw [hbx]; split_ifs <;> wr_omega
    have hprod_le1 : ((v >>> X.1) &&& 1) * (1 - ((v >>> Y.1) &&& 1)) ≤ 1 := by
      rw [hbx, hby]; split_ifs <;> wr_omega
    sep_step; rw [hql_eq, hqr_eq] at hbad
    sep_step; sep_step
    · sep_step; sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [hsub_val, ← hbad, hcond]; rfl)
    · sep_step; sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [hsub_val, ← hbad]; simp [hcond])
  · have hbuf_eq : buf = deltaTableList A :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdt_len] using hinv_2)
    subst hbuf_eq
    sep_step; sep_step
    rw [hacc_eq]
    sep_run

/-- Build `DTA.labPred σ nv P X` (`Q = 2`, `init = 0`) using precomputed `predBuf` at `out`. -/
wram_def dtaLabPredWram (sigma, V, X, predBuf, out) {
  tot := 4 * V
  deltaLen := sigma * tot
  for idx in 0 .. deltaLen {
    a := idx / tot
    rem1 := idx % tot
    v := rem1 / 4
    rem2 := rem1 % 4
    ql := rem2 / 2
    qr := rem2 % 2
    bx := (v >>> X) &&& 1
    pa := mem[predBuf + a]
    bad := ql + qr + bx * (1 - pa)
    val := 1
    if bad == 0 { val := 0 }
    mem[out + idx] := val
  }
  mem[out + deltaLen] := 1
  mem[out + deltaLen + 1] := 0
  return 0
}

def dtaLabPredSpec (w : ℕ) : Spec (Σ σ nv : ℕ, (Fin σ → Bool) × Fin nv) where
  pre := fun ⟨σ, nv, P, X⟩ args =>
    let deltaLen := σ * (2 ^ nv * 2 * 2)
    let predList := (List.finRange σ).map fun a => if P a then 1 else 0
    ⨆ (predBuf : ℕ) (out : ℕ),
      ⌜args = [σ, 2 ^ nv, X.1, predBuf, out] ∧
        0 < σ ∧
        out + deltaLen + 2 < 2 ^ w ∧
        predBuf + σ < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list predBuf predList *
      Assn.free out (deltaLen + 2) *
      $ ((150 * deltaLen + 100 : ℕ) : ℤ)
  post := fun ⟨σ, nv, P, X⟩ args v =>
    let A := DTA.labPred σ nv P X
    let deltaLen := σ * (2 ^ nv * 2 * 2)
    let predList := (List.finRange σ).map fun a => if P a then 1 else 0
    ⨆ (predBuf : ℕ) (out : ℕ),
      ⌜args = [σ, 2 ^ nv, X.1, predBuf, out] ∧ v = 0⌝ *
      Assn.list predBuf predList *
      Assn.list out (deltaTableList A) *
      Assn.list (out + deltaLen) (acceptTableList A)

theorem dtaLabPredWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dtaLabPredWram) :
    Meets w p f (dtaLabPredSpec w) := by
  sep_enter ⟨σ, nv, P, X⟩ with hσ houtw hpredw hw10
  dsimp only [dtaLabPredSpec] at *
  wr_set A := DTA.labPred σ nv P X
  wr_set predList := (List.finRange σ).map fun a => if P a then 1 else 0
  wr_set tot := 2 ^ nv * 2 * 2
  wr_set deltaLen := σ * tot
  have hdt_len : (deltaTableList A).length = deltaLen := by
    simpa [A, DTA.labPred, tot, deltaLen] using length_deltaTableList A
  have hacc_eq : acceptTableList A = [1, 0] := by simp [acceptTableList, A, DTA.labPred, List.finRange]
  have hpl_len : predList.length = σ := by simp [predList]
  have htot_eq : 4 * 2 ^ nv = tot := by wr_omega
  have htot_pos : 0 < tot := by have := Nat.two_pow_pos nv; wr_omega
  have htot_lt : tot < 2 ^ w := by
    have : tot ≤ deltaLen := Nat.le_mul_of_pos_left tot hσ; wr_omega
  sep_words
  sep_apply free_split_delta_acc out deltaLen 2
  sep_step; rw [htot_eq] at htot_1; subst tot_1
  sep_step
  sep_for (fun idx (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[σ, 2 ^ nv, X.1, predBuf, out, tot, deltaLen, idx,
      st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
      idx ≤ deltaLen ∧ st.1.length = deltaLen ∧
      ∀ j < idx, st.1.getD j 0 = (deltaTableList A).getD j 0,
      135 * (deltaLen - idx) + 40,
      [Assn.list predBuf predList, Assn.list out st.1, Assn.list (out + deltaLen) (List.replicate 2 0)]⟩)
    with ⟨buf, a0, r1, v0, r2, ql0, qr0, bx0, pa0, bad0, val0⟩
  · obtain ⟨ha, hv, hql, hqr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := 2) (by wr_omega) hhi
    have hdt_at := deltaTableList_getElem_decomp A idx hhi ha hv hql hqr
    wr_set a := idx / tot
    wr_set rem1 := idx % tot
    wr_set v := rem1 / 4
    wr_set rem2 := rem1 % 4
    wr_set ql := rem2 / 2
    wr_set qr := rem2 % 2
    have hbx := shr_and_one_eq_testBit v X.1
    have hpa_get : predList[a]'(by wr_omega) = if P ⟨a, ha⟩ then 1 else 0 := by simp [predList]
    have hlp_val : (deltaTableList A)[idx]'(by wr_omega) =
        if ql + qr + ((v >>> X.1) &&& 1) * (1 - (if P ⟨a, ha⟩ then 1 else 0)) = 0 then 0 else 1 := by
      rw [hdt_at, hbx]
      change (if (ql == 0 && qr == 0 && (!v.testBit X.1 || P ⟨a, ha⟩)) = true then (⟨0, by wr_omega⟩ : Fin 2)
        else ⟨1, by wr_omega⟩).1 = _
      cases hx : v.testBit X.1 <;> cases hp' : P ⟨a, ha⟩ <;>
        rcases (show ql = 0 ∨ ql = 1 by wr_omega) with hq1 | hq1 <;>
        rcases (show qr = 0 ∨ qr = 1 by wr_omega) with hq2 | hq2 <;> simp [hq1, hq2]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hbx_eq : bx = (v >>> X.1) &&& 1 := by rw [hbx_1, hv_1]
    have hql_eq : rem2_1 / 2 = ql := by rw [hrem2_1]
    have hqr_eq : rem2_1 % 2 = qr := by rw [hrem2_1]
    subst hbx_eq
    rw [hpa_get] at hpa; subst pa
    have hpa_le1 : (if P ⟨a, ha⟩ = true then 1 else 0) ≤ 1 := by split_ifs <;> wr_omega
    have hprod_le1 : ((v >>> X.1) &&& 1) * (1 - (if P ⟨a, ha⟩ = true then 1 else 0)) ≤ 1 := by
      rw [hbx]; split_ifs <;> wr_omega
    sep_step; rw [hql_eq, hqr_eq] at hbad
    sep_step; sep_step
    · sep_step; sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [hlp_val, ← hbad, hcond]; rfl)
    · sep_step; sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [hlp_val, ← hbad]; simp [hcond])
  · have hbuf_eq : buf = deltaTableList A :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdt_len] using hinv_2)
    subst hbuf_eq
    sep_step; sep_step
    rw [hacc_eq]
    sep_run

/-- Build `DTA.isSingleton σ nv X` (`Q = 3`, `init = 0`) at `out`. -/
wram_def dtaIsSingletonWram (sigma, V, X, out) {
  tot := 9 * V
  deltaLen := sigma * tot
  for idx in 0 .. deltaLen {
    rem1 := idx % tot
    v := rem1 / 9
    rem2 := rem1 % 9
    ql := rem2 / 3
    qr := rem2 % 3
    bx := (v >>> X) &&& 1
    s := bx + ql + qr
    if 2 < s { s := 2 }
    mem[out + idx] := s
  }
  mem[out + deltaLen] := 0
  mem[out + deltaLen + 1] := 1
  mem[out + deltaLen + 2] := 0
  return 0
}

def dtaIsSingletonSpec (w : ℕ) : Spec (Σ _σ nv : ℕ, Fin nv) where
  pre := fun ⟨σ, nv, X⟩ args =>
    let deltaLen := σ * (2 ^ nv * 3 * 3)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, X.1, out] ∧
        0 < σ ∧
        out + deltaLen + 3 < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.free out (deltaLen + 3) *
      $ ((130 * deltaLen + 100 : ℕ) : ℤ)
  post := fun ⟨σ, nv, X⟩ args v =>
    let A := DTA.isSingleton σ nv X
    let deltaLen := σ * (2 ^ nv * 3 * 3)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, X.1, out] ∧ v = 0⌝ *
      Assn.list out (deltaTableList A) *
      Assn.list (out + deltaLen) (acceptTableList A)

theorem dtaIsSingletonWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dtaIsSingletonWram) :
    Meets w p f (dtaIsSingletonSpec w) := by
  sep_enter ⟨σ, nv, X⟩ with hσ houtw hw10
  dsimp only [dtaIsSingletonSpec] at *
  wr_set A := DTA.isSingleton σ nv X
  wr_set tot := 2 ^ nv * 3 * 3
  wr_set deltaLen := σ * tot
  have hdt_len : (deltaTableList A).length = deltaLen := by
    simpa [A, DTA.isSingleton, tot, deltaLen] using length_deltaTableList A
  have hacc_eq : acceptTableList A = [0, 1, 0] := by
    simp [acceptTableList, A, DTA.isSingleton, List.finRange]
  have htot_eq : 9 * 2 ^ nv = tot := by wr_omega
  have htot_pos : 0 < tot := by have := Nat.two_pow_pos nv; wr_omega
  have htot_lt : tot < 2 ^ w := by
    have : tot ≤ deltaLen := Nat.le_mul_of_pos_left tot hσ; wr_omega
  sep_words
  sep_apply free_split_delta_acc out deltaLen 3
  sep_step; rw [htot_eq] at htot_1; subst tot_1
  sep_step
  sep_for (fun idx (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[σ, 2 ^ nv, X.1, out, tot, deltaLen, idx,
      st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      idx ≤ deltaLen ∧ st.1.length = deltaLen ∧
      ∀ j < idx, st.1.getD j 0 = (deltaTableList A).getD j 0,
      115 * (deltaLen - idx) + 45,
      [Assn.list out st.1, Assn.list (out + deltaLen) (List.replicate 3 0)]⟩)
    with ⟨buf, r1, v0, r2, ql0, qr0, bx0, s0⟩
  · obtain ⟨ha, hv, hql, hqr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := 3) (by wr_omega) hhi
    have hdt_at := deltaTableList_getElem_decomp A idx hhi ha hv hql hqr
    wr_set rem1 := idx % tot
    wr_set v := rem1 / 9
    wr_set rem2 := rem1 % 9
    wr_set ql := rem2 / 3
    wr_set qr := rem2 % 3
    have hbx := shr_and_one_eq_testBit v X.1
    have hbx_le1 : ((v >>> X.1) &&& 1) ≤ 1 := by rw [hbx]; split_ifs <;> wr_omega
    have hsing_val : (deltaTableList A)[idx]'(by wr_omega) =
        min (((v >>> X.1) &&& 1) + ql + qr) 2 := by
      rw [hdt_at, hbx]; rfl
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hbx_eq : bx = (v >>> X.1) &&& 1 := by rw [hbx_1, hv_1]
    have hql_eq : rem2_1 / 3 = ql := by rw [hrem2_1]
    have hqr_eq : rem2_1 % 3 = qr := by rw [hrem2_1]
    subst hbx_eq
    sep_step; rw [hql_eq, hqr_eq] at hs
    sep_step
    · sep_step; sep_step
      have h2 : (deltaTableList A)[idx]'(by wr_omega) = 2 := by rw [hsing_val]; wr_omega
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 h2.symm
    · sep_step; sep_step
      have hs' : s = (deltaTableList A)[idx]'(by wr_omega) := by rw [hsing_val]; wr_omega
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 hs'
  · have hbuf_eq : buf = deltaTableList A :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdt_len] using hinv_2)
    subst hbuf_eq
    sep_step; sep_step; sep_step
    rw [hacc_eq]
    sep_run

/-- Pure Word-RAM helper computing `DTA.childStep (dir != 0) (bx == 1) (byy == 1) ql qr`. -/
wram_def childStepWram (dir, bx, byy, ql, qr) {
  if bx == 0 {
    if byy == 0 {
      if ql == 0 {
        if qr == 0 { return 0 } else {
          if qr == 2 { return 2 } else { return 3 }
        }
      } else {
        if ql == 2 {
          if qr == 0 { return 2 } else { return 3 }
        } else { return 3 }
      }
    } else {
      if ql == 0 {
        if qr == 0 { return 1 } else { return 3 }
      } else { return 3 }
    }
  } else {
    if byy == 0 {
      if dir == 0 {
        if ql == 1 {
          if qr == 0 { return 2 } else { return 3 }
        } else { return 3 }
      } else {
        if ql == 0 {
          if qr == 1 { return 2 } else { return 3 }
        } else { return 3 }
      }
    } else { return 3 }
  }
}

def childStepWramSpec (w : ℕ) : Spec (Bool × Bool × Bool × ℕ × ℕ) where
  pre := fun (dir, bx, byy, ql, qr) args =>
    ⌜args = [if dir then 1 else 0, if bx then 1 else 0, if byy then 1 else 0, ql, qr] ∧
      ql < 4 ∧ qr < 4 ∧ 10 < 2 ^ w⌝ *
    $ (60 : ℤ)
  post := fun (dir, bx, byy, ql, qr) args v =>
    ⌜args = [if dir then 1 else 0, if bx then 1 else 0, if byy then 1 else 0, ql, qr] ∧
      v = DTA.childStep dir bx byy ql qr⌝

theorem childStepWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some childStepWram) :
    Meets w p f (childStepWramSpec w) := by
  sep_enter ⟨dir, bx, byy, ql, qr⟩ with hql hqr hw10
  dsimp only [childStepWramSpec] at *
  sep_words
  cases bx <;> cases byy <;> cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at *
  · -- false, false, false
    sep_step; sep_step; sep_step
    · sep_step
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
      · sep_step
        · sep_run; simp [DTA.childStep, hcond_2, hcond_4]
        · sep_run; simp [DTA.childStep, hcond_2, hcond_3, hcond_4]
    · sep_step
      · sep_step
        · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
        · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
  · -- false, false, true
    sep_step; sep_step; sep_step
    · sep_step
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
      · sep_step
        · sep_run; simp [DTA.childStep, hcond_2, hcond_4]
        · sep_run; simp [DTA.childStep, hcond_2, hcond_3, hcond_4]
    · sep_step
      · sep_step
        · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
        · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
  · -- false, true, false
    sep_step; sep_step; sep_step
    · sep_step
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
    · sep_run; simp [DTA.childStep, hcond_2]
  · -- false, true, true
    sep_step; sep_step; sep_step
    · sep_step
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
      · sep_run; simp [DTA.childStep, hcond_2, hcond_3]
    · sep_run; simp [DTA.childStep, hcond_2]
  · -- true, false, false
    sep_step; sep_step; sep_step; sep_step
    · sep_step
      · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
      · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
    · sep_run; simp [DTA.childStep, hcond_3]
  · -- true, false, true
    sep_step; sep_step; sep_step; sep_step
    · sep_step
      · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
      · sep_run; simp [DTA.childStep, hcond_3, hcond_4]
    · sep_run; simp [DTA.childStep, hcond_3]
  · -- true, true, false
    sep_step; sep_step; sep_run
  · -- true, true, true
    sep_step; sep_step; sep_run

/-- Build `DTA.childRel σ nv dir X Y` (`Q = 4`, `init = 0`) at `out`. -/
wram_def dtaChildRelWram (stepP : ℕ) (sigma, V, dir, X, Y, out) {
  tot := 16 * V
  deltaLen := sigma * tot
  for idx in 0 .. deltaLen {
    rem1 := idx % tot
    v := rem1 / 16
    rem2 := rem1 % 16
    ql := rem2 / 4
    qr := rem2 % 4
    bx := (v >>> X) &&& 1
    byy := (v >>> Y) &&& 1
    val := stepP(dir, bx, byy, ql, qr)
    mem[out + idx] := val
  }
  mem[out + deltaLen] := 0
  mem[out + deltaLen + 1] := 0
  mem[out + deltaLen + 2] := 1
  mem[out + deltaLen + 3] := 0
  return 0
}

def dtaChildRelSpec (w : ℕ) : Spec (Σ _σ nv : ℕ, Bool × Fin nv × Fin nv) where
  pre := fun ⟨σ, nv, dir, X, Y⟩ args =>
    let deltaLen := σ * (2 ^ nv * 4 * 4)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, if dir then 1 else 0, X.1, Y.1, out] ∧
        0 < σ ∧
        out + deltaLen + 4 < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.free out (deltaLen + 4) *
      $ ((180 * deltaLen + 120 : ℕ) : ℤ)
  post := fun ⟨σ, nv, dir, X, Y⟩ args v =>
    let A := DTA.childRel σ nv dir X Y
    let deltaLen := σ * (2 ^ nv * 4 * 4)
    ⨆ out : ℕ,
      ⌜args = [σ, 2 ^ nv, if dir then 1 else 0, X.1, Y.1, out] ∧ v = 0⌝ *
      Assn.list out (deltaTableList A) *
      Assn.list (out + deltaLen) (acceptTableList A)

theorem dtaChildRelWram_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (dtaChildRelWram stepP))
    (hstep : Meets w p stepP (childStepWramSpec w)) :
    Meets w p f (dtaChildRelSpec w) := by
  sep_enter ⟨σ, nv, dir, X, Y⟩ with hσ houtw hw10
  dsimp only [dtaChildRelSpec] at *
  wr_set A := DTA.childRel σ nv dir X Y
  wr_set tot := 2 ^ nv * 4 * 4
  wr_set deltaLen := σ * tot
  have hdt_len : (deltaTableList A).length = deltaLen := by
    simpa [A, DTA.childRel, tot, deltaLen] using length_deltaTableList A
  have hacc_eq : acceptTableList A = [0, 0, 1, 0] := by
    simp [acceptTableList, A, DTA.childRel, List.finRange]
  have htot_eq : 16 * 2 ^ nv = tot := by wr_omega
  have htot_pos : 0 < tot := by have := Nat.two_pow_pos nv; wr_omega
  have htot_lt : tot < 2 ^ w := by
    have : tot ≤ deltaLen := Nat.le_mul_of_pos_left tot hσ; wr_omega
  sep_words
  sep_apply free_split_delta_acc out deltaLen 4
  sep_step; rw [htot_eq] at htot_1; subst tot_1
  sep_step
  sep_for (fun idx (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[σ, 2 ^ nv, if dir then 1 else 0, X.1, Y.1, out, tot, deltaLen, idx,
      st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
      idx ≤ deltaLen ∧ st.1.length = deltaLen ∧
      ∀ j < idx, st.1.getD j 0 = (deltaTableList A).getD j 0,
      165 * (deltaLen - idx) + 50,
      [Assn.list out st.1, Assn.list (out + deltaLen) (List.replicate 4 0)]⟩)
    with ⟨buf, r1, v0, r2, ql0, qr0, bx0, by0, val0⟩
  · obtain ⟨ha, hv, hql, hqr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := 4) (by wr_omega) hhi
    have hdt_at := deltaTableList_getElem_decomp A idx hhi ha hv hql hqr
    wr_set rem1 := idx % tot
    wr_set v := rem1 / 16
    wr_set rem2 := rem1 % 16
    wr_set ql := rem2 / 4
    wr_set qr := rem2 % 4
    have hbx := shr_and_one_eq_testBit v X.1
    have hby := shr_and_one_eq_testBit v Y.1
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hbx_eq : bx = if v.testBit X.1 then 1 else 0 := by rw [hbx_1, hv_1, hbx]
    have hby_eq : byy = if v.testBit Y.1 then 1 else 0 := by rw [hbyy, hv_1, hby]
    have hql_eq : rem2_1 / 4 = ql := by rw [hrem2_1]
    have hqr_eq : rem2_1 % 4 = qr := by rw [hrem2_1]
    subst hbx_eq; subst hby_eq
    sep_step from (dir, v.testBit X.1, v.testBit Y.1, ql, qr)
    -- preserve `val` equality before store shadows `hval`
    have hval0 := hval
    sep_step
    have hval_eq : DTA.childStep dir (v.testBit X.1) (v.testBit Y.1) ql qr =
        (deltaTableList A)[idx]'(by wr_omega) := by
      rw [hdt_at]; rfl
    exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 (by rw [hval0, hval_eq])
  · have hbuf_eq : buf = deltaTableList A :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdt_len] using hinv_2)
    subst hbuf_eq
    sep_step; sep_step; sep_step; sep_step
    rw [hacc_eq]
    sep_run

/-! ## 5. Linked deterministic module `dtaAtomicMod` -/

/-- Parameter-free deterministic Word-RAM module for integer powers, label predicates, and
atomic DTA construction. -/
def dtaAtomicMod : Module String :=
  ⟨[("pow2Proc", fun _ => pow2Proc),
    ("pow3Proc", fun _ => pow3Proc),
    ("evalPredWram", fun _ => evalPredWram),
    ("fillPredArr", fun idx => fillPredArr (idx "pow3Proc") (idx "evalPredWram")),
    ("dtaBotWram", fun _ => dtaBotWram),
    ("dtaSubWram", fun _ => dtaSubWram),
    ("dtaLabPredWram", fun _ => dtaLabPredWram),
    ("dtaIsSingletonWram", fun _ => dtaIsSingletonWram),
    ("childStepWram", fun _ => childStepWram),
    ("dtaChildRelWram", fun idx => dtaChildRelWram (idx "childStepWram"))]⟩

end MinorDecomp.Mso
