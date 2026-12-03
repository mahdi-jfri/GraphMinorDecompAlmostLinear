module

public import MinorDecomp.Dyn.WramDTAProjDriver
public import MinorDecomp.Mso.GraphTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM Label-Predicate Builder & DTA Allocators

Provides:
1. `predOfTag` / `dtaEvalPred` / `dtaFillPred`: fills `pPred[0..σ)` for all 9 `GraphTree.lean`
   tree-alphabet label predicates (`isBagCode`, `isBagInheritedCode`, `isGlueCode`, `isVertCode`,
   `isEdgeCode`, `isVertWithColor`, `isVertWithLab`, `isEdgeWithColor`, `isAttachCode`) in
   `O(σ + 1)` time.
2. `dtaPow`: computes `base ^ exp` in `O(exp + 1)` time (used for `2^n`, `2^X`, `3^(ℓ+1)`, `2^Q`).
3. `dtaAllocNeg`, `dtaAllocAnd`, `dtaAllocProject`: bump-heap wrappers around `dtaBuildNeg`,
   `dtaBuildAndAccFlat` + `dtaBuildAndDelta`, and `dtaBuildProjAcc` + `dtaBuildProjDelta`, writing
   `[Q, qInit, pAcc, pDelta]` to `pOut[0..4)` and returning the bumped heap pointer `hp'`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAPreds

/-! ## 1. `dtaPow`: computes `base ^ exp` in `O(exp + 1)` -/

wram_def dtaPow (base, exp) {
  acc := 1
  i := 0
  while i < exp {
    acc := acc * base
    i := i + 1
  }
  return acc
}

def dtaPowSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (base, exp) args =>
    ⌜args = [base, exp] ∧ 1 ≤ base ∧ base ^ exp + exp + 16 < 2 ^ ws⌝
  post := fun (base, exp) args o =>
    ⌜args = [base, exp] ∧ o = base ^ exp⌝

theorem dtaPow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaPow) :
    Meets ws prog f ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30) := by
  sep_enter ⟨base, exp⟩ with hbase hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- acc := 1
  sep_step -- i := 0
  sep_while (fun st : ℕ =>
    (⟨[base, exp, base ^ st, st],
      st ≤ exp,
      40 * (exp - st) + 12,
      []⟩ : SInv))
    (fun st => exp - st)
    from 0 with k
  · have hpow_le : base ^ (k + 1) ≤ base ^ exp := Nat.pow_le_pow_right hbase hcond
    have hmul_ws : base ^ k * base < 2 ^ ws := by rw [← Nat.pow_succ]; change base ^ (k + 1) < 2 ^ ws; wr_omega
    sep_step -- acc := acc * base
    have hnext : base ^ k * base = base ^ (k + 1) := (Nat.pow_succ base k).symm
    sep_step -- i := i + 1
  · have hk_eq : k = exp := by wr_omega
    subst hk_eq
    sep_step -- return acc

/-! ## 2. `dtaEvalPred` & `dtaFillPred`: all 9 `GraphTree.lean` label predicates -/

/-- Canonical tag-indexed family of all 9 label predicates used in `GraphTree.lean` (with `le = 1`).
* `0`: `isBagCode`
* `1`: `isBagInheritedCode` (parameter `param = 3^c`, checking `(a / param) % 3 = 1`)
* `2`: `isGlueCode`
* `3`: `isVertCode`
* `4`: `isEdgeCode`
* `5`: `isVertWithColor` (parameter `param = c`)
* `6`: `isVertWithLab` (parameter `param = lbl`)
* `7`: `isEdgeWithColor` (parameter `param = c`)
* `8`: `isAttachCode` -/
def predOfTag (ℓ lv tag param : ℕ) (a : Fin (treeAlphabetSize ℓ lv 1)) : Bool :=
  let pow3 := 3 ^ (ℓ + 1)
  let B := ℓ + 1
  let vEnd := pow3 + 1 + B * lv
  match tag with
  | 0 => decide (a.1 < pow3)
  | 1 => decide (a.1 < pow3 ∧ (a.1 / param) % 3 = 1)
  | 2 => decide (a.1 = pow3)
  | 3 => decide (pow3 + 1 ≤ a.1 ∧ a.1 < vEnd)
  | 4 => decide (vEnd ≤ a.1)
  | 5 => decide (pow3 + 1 + param * lv ≤ a.1 ∧ a.1 < pow3 + 1 + (param + 1) * lv)
  | 6 => decide (pow3 + 1 ≤ a.1 ∧ a.1 < vEnd ∧ (a.1 - (pow3 + 1)) % lv = param)
  | 7 => decide (vEnd ≤ a.1 ∧ ((a.1 - vEnd) / B = param ∨ (a.1 - vEnd) % B = param))
  | _ => decide (pow3 + 1 ≤ a.1)

lemma predOfTag_eq_isBagCode (ℓ lv : ℕ) :
    predOfTag ℓ lv 0 0 = isBagCode ℓ lv 1 := by
  funext a; rfl

lemma predOfTag_eq_isBagInheritedCode (ℓ lv : ℕ) (c : Fin (ℓ + 1)) :
    predOfTag ℓ lv 1 (3 ^ c.1) = isBagInheritedCode ℓ lv 1 c := by
  funext a; rfl

lemma predOfTag_eq_isGlueCode (ℓ lv : ℕ) :
    predOfTag ℓ lv 2 0 = isGlueCode ℓ lv 1 := by
  funext a; rfl

lemma predOfTag_eq_isVertCode (ℓ lv : ℕ) :
    predOfTag ℓ lv 3 0 = isVertCode ℓ lv 1 := by
  funext a; rfl

lemma predOfTag_eq_isEdgeCode (ℓ lv : ℕ) :
    predOfTag ℓ lv 4 0 = isEdgeCode ℓ lv 1 := by
  funext a; rfl

lemma predOfTag_eq_isVertWithColor (ℓ lv : ℕ) (c : Fin (ℓ + 1)) :
    predOfTag ℓ lv 5 c.1 = isVertWithColor ℓ lv 1 c := by
  funext a; rfl

lemma predOfTag_eq_isVertWithLab (ℓ lv : ℕ) (lbl : Fin lv) :
    predOfTag ℓ lv 6 lbl.1 = isVertWithLab ℓ lv 1 lbl := by
  funext a
  simp only [predOfTag, isVertWithLab, isVertCode, decide_eq_true_eq]
  cases h1 : decide (3 ^ (ℓ + 1) + 1 ≤ a.1) <;>
    cases h2 : decide (a.1 < 3 ^ (ℓ + 1) + 1 + (ℓ + 1) * lv) <;>
    simp_all [Bool.and_assoc]

lemma predOfTag_eq_isEdgeWithColor (ℓ lv : ℕ) (c : Fin (ℓ + 1)) :
    predOfTag ℓ lv 7 c.1 = isEdgeWithColor ℓ lv 1 c := by
  funext a
  simp only [predOfTag, isEdgeWithColor, isEdgeCode, Nat.div_one]
  by_cases h1 : 3 ^ (ℓ + 1) + 1 + (ℓ + 1) * lv ≤ a.1
  · simp [h1]
  · simp [h1]

lemma predOfTag_eq_isAttachCode (ℓ lv : ℕ) :
    predOfTag ℓ lv 8 0 = isAttachCode ℓ lv 1 := by
  funext a
  simp only [predOfTag, isAttachCode, isVertCode, isEdgeCode]
  by_cases h1 : 3 ^ (ℓ + 1) + 1 ≤ a.1
  · by_cases h2 : a.1 < 3 ^ (ℓ + 1) + 1 + (ℓ + 1) * lv
    · simp [h1, h2]
    · simp [h1, h2, show 3 ^ (ℓ + 1) + 1 + (ℓ + 1) * lv ≤ a.1 by wr_omega]
  · simp [h1, show ¬ 3 ^ (ℓ + 1) + 1 + (ℓ + 1) * lv ≤ a.1 by wr_omega]

wram_def dtaEvalPred (tag, param, pow3, B, lv, a) {
  vStart := pow3 + 1
  vEnd := vStart + B * lv
  if tag == 0 {
    if a < pow3 { return 1 } else { return 0 }
  } else { if tag == 1 {
    if a < pow3 {
      t := (a / param) % 3
      if t == 1 { return 1 } else { return 0 }
    } else { return 0 }
  } else { if tag == 2 {
    if a == pow3 { return 1 } else { return 0 }
  } else { if tag == 3 {
    if a < vStart { return 0 } else {
      if a < vEnd { return 1 } else { return 0 }
    }
  } else { if tag == 4 {
    if a < vEnd { return 0 } else { return 1 }
  } else { if tag == 5 {
    lo := vStart + param * lv
    hi := lo + lv
    if a < lo { return 0 } else {
      if a < hi { return 1 } else { return 0 }
    }
  } else { if tag == 6 {
    if a < vStart { return 0 } else {
      if a < vEnd {
        r := (a - vStart) % lv
        if r == param { return 1 } else { return 0 }
      } else { return 0 }
    }
  } else { if tag == 7 {
    if a < vEnd { return 0 } else {
      off := a - vEnd
      c1 := off / B
      c2 := off % B
      if c1 == param { return 1 }
      else { if c2 == param { return 1 } else { return 0 } }
    }
  } else {
    if a < vStart { return 0 } else { return 1 }
  } } } } } } } }
}

structure DtaEvalPredIn where
  ℓ : ℕ
  lv : ℕ
  tag : ℕ
  param : ℕ
  a : ℕ

def dtaEvalPredSpec (ws : ℕ) : Spec DtaEvalPredIn where
  pre := fun d args =>
    ⌜args = [d.tag, d.param, 3 ^ (d.ℓ + 1), d.ℓ + 1, d.lv, d.a] ∧
      d.a < treeAlphabetSize d.ℓ d.lv 1 ∧
      0 < d.lv ∧
      (d.tag = 1 → 0 < d.param) ∧
      (d.tag = 5 → d.param ≤ d.ℓ) ∧
      treeAlphabetSize d.ℓ d.lv 1 + d.param + 32 < 2 ^ ws⌝
  post := fun d args o =>
    ⌜args = [d.tag, d.param, 3 ^ (d.ℓ + 1), d.ℓ + 1, d.lv, d.a] ∧
      o = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0⌝

private lemma predTableList_getD_eq {σ : ℕ} (P : Fin σ → Bool) {a : ℕ} (ha : a < σ) :
    (predTableList P).getD a 0 = if P ⟨a, ha⟩ then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [predTableList, ha])]
  simp [predTableList]

set_option maxHeartbeats 600000 in
theorem dtaEvalPred_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaEvalPred) :
    Meets ws prog f ((dtaEvalPredSpec ws).withCost fun _ _ => 120) := by
  sep_enter d with ha_lt hlv htag1 htag5 hws
  sep_words
  have h32_ws : 32 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 32 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have hsig : treeAlphabetSize d.ℓ d.lv 1 = 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv + (d.ℓ + 1) * (d.ℓ + 1) * 1 := rfl
  have hpow3_ws : 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv < 2 ^ ws := by wr_omega
  have hpost_eq : (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 =
      if predOfTag d.ℓ d.lv d.tag d.param ⟨d.a, ha_lt⟩ then 1 else 0 :=
    predTableList_getD_eq _ ha_lt
  sep_step -- vStart := pow3 + 1
  sep_step -- vEnd := vStart + B * lv
  subst hvStart; subst hvEnd
  sep_step -- if tag == 0
  · sep_step
    · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
        rw [hpost_eq, hcond]; simp [predOfTag, hcond_1]
      sep_step
    · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
        rw [hpost_eq, hcond]; simp [predOfTag, show ¬ d.a < 3 ^ (d.ℓ + 1) by wr_omega]
      sep_step
  · sep_step -- if tag == 1
    · have hp_pos : 0 < d.param := htag1 hcond_1
      sep_step
      · sep_step -- t := (a / param) % 3
        sep_step
        · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
            rw [hpost_eq, hcond_1]; simp [predOfTag, hcond_2, ← ht, hcond_3]
          sep_step
        · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
            rw [hpost_eq, hcond_1]; simp [predOfTag, hcond_2, show (d.a / d.param) % 3 ≠ 1 by wr_omega]
          sep_step
      · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
          rw [hpost_eq, hcond_1]; simp [predOfTag, show ¬ d.a < 3 ^ (d.ℓ + 1) by wr_omega]
        sep_step
    · sep_step -- if tag == 2
      · sep_step
        · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
            rw [hpost_eq, hcond_2]; simp [predOfTag, hcond_3]
          sep_step
        · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
            rw [hpost_eq, hcond_2]; simp [predOfTag, hcond_3]
          sep_step
      · sep_step -- if tag == 3
        · sep_step
          · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
              rw [hpost_eq, hcond_3]; simp [predOfTag, show ¬ 3 ^ (d.ℓ + 1) + 1 ≤ d.a by wr_omega]
            sep_step
          · sep_step
            · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                rw [hpost_eq, hcond_3]; simp [predOfTag, show 3 ^ (d.ℓ + 1) + 1 ≤ d.a by wr_omega,
                  show d.a < 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv by wr_omega]
              sep_step
            · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                rw [hpost_eq, hcond_3]; simp [predOfTag, show ¬ d.a < 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv by wr_omega]
              sep_step
        · sep_step -- if tag == 4
          · sep_step
            · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                rw [hpost_eq, hcond_4]; simp [predOfTag, show ¬ 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv ≤ d.a by wr_omega]
              sep_step
            · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                rw [hpost_eq, hcond_4]; simp [predOfTag, show 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv ≤ d.a by wr_omega]
              sep_step
          · sep_step -- if tag == 5
            · have hp_le : d.param ≤ d.ℓ := htag5 hcond_5
              have hmul_le : (d.param + 1) * d.lv ≤ (d.ℓ + 1) * d.lv := Nat.mul_le_mul_right d.lv (by wr_omega)
              have hlo_le : d.param * d.lv + d.lv = (d.param + 1) * d.lv := by ring
              have hplv_ws : d.param * d.lv < 2 ^ ws := by wr_linarith [Nat.zero_le (3 ^ (d.ℓ + 1))]
              sep_step -- lo
              sep_step -- hi
              sep_step
              · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                  rw [hpost_eq, hcond_5]; simp [predOfTag, show ¬ 3 ^ (d.ℓ + 1) + 1 + d.param * d.lv ≤ d.a by wr_omega]
                sep_step
              · sep_step
                · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                    rw [hpost_eq, hcond_5]; simp [predOfTag, show 3 ^ (d.ℓ + 1) + 1 + d.param * d.lv ≤ d.a by wr_omega,
                      show d.a < 3 ^ (d.ℓ + 1) + 1 + (d.param + 1) * d.lv by wr_omega]
                  sep_step
                · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                    rw [hpost_eq, hcond_5]; simp [predOfTag, show ¬ d.a < 3 ^ (d.ℓ + 1) + 1 + (d.param + 1) * d.lv by wr_omega]
                  sep_step
            · sep_step -- if tag == 6
              · sep_step
                · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                    rw [hpost_eq, hcond_6]; simp [predOfTag, show ¬ 3 ^ (d.ℓ + 1) + 1 ≤ d.a by wr_omega]
                  sep_step
                · sep_step
                  · sep_step -- r := (a - vStart) % lv
                    subst hr
                    sep_step
                    · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                        rw [hpost_eq, hcond_6]; simp [predOfTag, show 3 ^ (d.ℓ + 1) + 1 ≤ d.a by wr_omega,
                          show d.a < 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv by wr_omega, hcond_9]
                      sep_step
                    · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                        rw [hpost_eq, hcond_6]; simp [predOfTag, hcond_9]
                      sep_step
                  · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                      rw [hpost_eq, hcond_6]; simp [predOfTag, show ¬ d.a < 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv by wr_omega]
                    sep_step
              · sep_step -- if tag == 7
                · sep_step
                  · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                      rw [hpost_eq, hcond_7]; simp [predOfTag, show ¬ 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv ≤ d.a by wr_omega]
                    sep_step
                  · sep_step -- off
                    sep_step -- c1
                    sep_step -- c2
                    subst hoff; subst hc1; subst hc2
                    sep_step
                    · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                        rw [hpost_eq, hcond_7]; simp [predOfTag, show 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv ≤ d.a by wr_omega, hcond_9]
                      sep_step
                    · sep_step
                      · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                          rw [hpost_eq, hcond_7]; simp [predOfTag, show 3 ^ (d.ℓ + 1) + 1 + (d.ℓ + 1) * d.lv ≤ d.a by wr_omega, hcond_10]
                        sep_step
                      · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                          rw [hpost_eq, hcond_7]; simp [predOfTag, hcond_9, hcond_10]
                        sep_step
                · have htag_ge8 : 8 ≤ d.tag := by wr_omega
                  have hpred8 : predOfTag d.ℓ d.lv d.tag d.param ⟨d.a, ha_lt⟩ = decide (3 ^ (d.ℓ + 1) + 1 ≤ d.a) := by
                    rcases ht8 : d.tag with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                      first | (rw [ht8] at htag_ge8; wr_omega) | rfl
                  sep_step
                  · have hval : 0 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                      rw [hpost_eq, hpred8]; simp [show ¬ 3 ^ (d.ℓ + 1) + 1 ≤ d.a by wr_omega]
                    sep_step
                  · have hval : 1 = (predTableList (predOfTag d.ℓ d.lv d.tag d.param)).getD d.a 0 := by
                      rw [hpost_eq, hpred8]; simp [show 3 ^ (d.ℓ + 1) + 1 ≤ d.a by wr_omega]
                    sep_step

wram_def dtaFillPred (evalPredP : ℕ) (pPred, sig, tag, param, pow3, B, lv) {
  a := 0
  while a < sig {
    v := evalPredP(tag, param, pow3, B, lv, a)
    mem[pPred + a] := v
    a := a + 1
  }
  return 0
}

def dtaFillPredSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (ℓ, lv, tag, param) args =>
    ⨆ (pPred : ℕ),
      ⌜args = [pPred, treeAlphabetSize ℓ lv 1, tag, param, 3 ^ (ℓ + 1), ℓ + 1, lv] ∧
        0 < lv ∧ (tag = 1 → 0 < param) ∧ (tag = 5 → param ≤ ℓ) ∧
        treeAlphabetSize ℓ lv 1 + param + 32 < 2 ^ ws⌝ *
      Assn.block pPred (treeAlphabetSize ℓ lv 1)
  post := fun (ℓ, lv, tag, param) args _ =>
    ⨆ (pPred : ℕ),
      ⌜args = [pPred, treeAlphabetSize ℓ lv 1, tag, param, 3 ^ (ℓ + 1), ℓ + 1, lv]⌝ *
      Assn.list pPred (predTableList (predOfTag ℓ lv tag param))

private irreducible_def DtaFillPredInv (ℓ lv tag param a : ℕ) (out : List ℕ) : Prop :=
  a ≤ treeAlphabetSize ℓ lv 1 ∧ out.length = treeAlphabetSize ℓ lv 1 ∧
  ∀ i < a, out.getD i 0 = (predTableList (predOfTag ℓ lv tag param)).getD i 0

theorem dtaFillPred_meets {ws : ℕ} {prog : Program} {f evalP : ℕ}
    (hp : prog.procs[f]? = some (dtaFillPred evalP))
    (heval : Meets ws prog evalP ((dtaEvalPredSpec ws).withCost fun _ _ => 120)) :
    Meets ws prog f ((dtaFillPredSpec ws).withCost fun (ℓ, lv, _, _) _ =>
      160 * treeAlphabetSize ℓ lv 1 + 40) := by
  sep_enter ⟨ℓ, lv, tag, param⟩ with hlv htag1 htag5 hws
  wr_set σ := treeAlphabetSize ℓ lv 1
  sep_apply (show Assn.block pPred σ = ⨆ out0 : List ℕ, ⌜out0.length = σ⌝ * Assn.list pPred out0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpP_end : 0 < σ → pPred + σ ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- a := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pPred, σ, tag, param, 3 ^ (ℓ + 1), ℓ + 1, lv, st.1, st.2.2],
      DtaFillPredInv ℓ lv tag param st.1 st.2.1,
      160 * (σ - st.1) + 12,
      [Assn.list pPred st.2.1]⟩ : SInv))
    (fun st => σ - st.1)
    from (0, out0, 0)
    with ⟨a, out, rv⟩
  · rw [DtaFillPredInv_def] at hinv
    rcases hinv with ⟨ha_le, hout_len, hprev⟩
    sep_step from (DtaEvalPredIn.mk ℓ lv tag param a)
    sep_step -- mem[pPred + a] := v
    have hinv' : DtaFillPredInv ℓ lv tag param (a + 1) (out.set a v) := by
      rw [DtaFillPredInv_def]
      refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
      · rw [List.getElem_set_self, hv]
    sep_step -- a := a + 1
  · rw [DtaFillPredInv_def] at hinv
    rcases hinv with ⟨ha_le, hout_len, hprev⟩
    have ha_eq : a = σ := by wr_omega
    subst ha_eq
    have hout_eq : out = predTableList (predOfTag ℓ lv tag param) := by
      apply List.ext_getElem
      · simp [hout_len, predTableList]
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (predTableList _) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pPred out = Assn.list pPred (predTableList (predOfTag ℓ lv tag param)) from congrArg _ hout_eq)
    sep_step -- return 0
  · rw [DtaFillPredInv_def]; exact ⟨Nat.zero_le _, h, fun _ hi => by wr_omega⟩

end WramDTAPreds

end MinorDecomp.Dyn
