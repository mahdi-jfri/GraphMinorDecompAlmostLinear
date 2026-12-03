/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
public import WordRAM.Sep.CostSpec
public import Mathlib.Computability.PartrecCode
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Size

/-!
# Universal Capped & Doubling Word-RAM Evaluator for `Nat.Partrec.Code`

This file provides a single, parameter-free, deterministic Word-RAM bytecode interpreter for
`Nat.Partrec.Code` (`folioApexCodeEvalMod`), used by **the apex-or-folio step of Lemma 14.1**
(Section 14) to evaluate computable parameter bounds and emit MSO₂ query formulas at run time
without parameter-dependent word sizes:

1. **Overflow-free arithmetic (`wramSqrt`, `wramUnpair`, `wramPairCapped`, `wramPair`):**
   Exact Word-RAM implementations of `Nat.sqrt`, `Nat.unpair`, capped `Nat.pair`, and uncapped
   `Nat.pair` with zero intermediate overflow.
2. **Flat bytecode compiler & pure capped stack machine (`codeArr`, `stepMachine`, `runMachine`):**
   Compiles any `c : Nat.Partrec.Code` into a flat `List ℕ` of 3-word records `(tag, a1, a2)`.
   Both `prec` and `rfind'` execute iteratively on a single stack frame, keeping stack depth
   bounded and guaranteeing monotonicity in the cap (`runMachine_mono`), completeness via
   `Nat.Partrec.Code.evaln` (`runMachine_complete`), soundness for total computable functions
   (`runMachine_sound`), and computable minimum cap (`minCodeCap`, `computable_minCodeCap`).
3. **Verified Word-RAM procedures (`writeConstListProc`, `evalCodeStep`, `evalCodeCapped`,
   `evalCodeDoubling`, `emitCodeListCapped`, `emitCodeListDoubling`):**
   - `evalCodeCapped` runs in `3 + 5 * cap` words of space and `O(cap * (Nat.size cap + 1) + 1)`
     time, returning `y + 1` iff `runMachine prog cap x = some y`.
   - `evalCodeDoubling` doubles `cap = 1, 2, 4, …` until `evalCodeCapped` succeeds, computing `f x`
     in space and time bounded purely by `minCodeCap c hc x` (independent of graph size `N`).
   - `emitCodeListCapped` and `emitCodeListDoubling` emit a computable `List ℕ` word-by-word
     using a length code and a word-indexing code while reusing a single scratch buffer.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

namespace FolioApexCodeEval

/-! ## Section 1: Overflow-free `sqrt`, `unpair`, and `pair` on the Word RAM -/

/-- Exact integer square root `Nat.sqrt n` by overflow-free binary search (`mid ≤ n / mid`). -/
wram_def wramSqrt (n) {
  if n < 2 {
    return n
  } else {
    lo := 1
    hi := n
    while lo + 1 < hi {
      mid := lo + (hi - lo) / 2
      q := n / mid
      if q < mid {
        hi := mid
      } else {
        lo := mid
      }
    }
    return lo
  }
}

/-- Specification of `wramSqrt`: computes `Nat.sqrt n` in `O(Nat.size n + 1)` steps. -/
def wramSqrtSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ n < 2 ^ w ∧ 2 < 2 ^ w⌝ * $ ((50 * (Nat.size n + 1) + 30 : ℕ) : ℤ)
  post := fun n args v =>
    ⌜args = [n] ∧ v = Nat.sqrt n⌝

private lemma size_div_two_lt {m : ℕ} (hm : 0 < m) : Nat.size (m / 2) < Nat.size m := by
  have hs : 0 < Nat.size m := Nat.size_pos.mpr hm
  have h1 : m / 2 < 2 ^ (Nat.size m - 1) := by
    have hlt : m < 2 ^ Nat.size m := Nat.lt_size_self m
    have hpow : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
      have : Nat.size m = (Nat.size m - 1) + 1 := by wr_omega
      conv_lhs => rw [this, pow_succ']
    wr_omega
  have hle : Nat.size (m / 2) ≤ Nat.size m - 1 := Nat.size_le.mpr h1
  wr_omega

theorem wramSqrt_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some wramSqrt) :
    Meets w prog f (wramSqrtSpec w) := by
  sep_enter n with hn hw2
  sep_step -- if n < 2
  · have hsq : n = Nat.sqrt n := by
      rcases (by wr_omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
    sep_run
  · have hn2 : 2 ≤ n := by wr_omega
    have hlo0 : 1 * 1 ≤ n := by wr_omega
    have hhi0 : n < n * n := by wr_nlinarith
    have hsz0 : Nat.size (n - 1 - 1) ≤ Nat.size n := Nat.size_le_size (by wr_omega)
    sep_step -- lo := 1
    sep_step -- hi := n
    sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
      (⟨[n, st.1, st.2.1, st.2.2.1, st.2.2.2],
        1 ≤ st.1 ∧ st.1 < st.2.1 ∧ st.2.1 ≤ n ∧ st.1 * st.1 ≤ n ∧ n < st.2.1 * st.2.1,
        50 * (Nat.size (st.2.1 - st.1 - 1) + 1) + 10, []⟩ : SInv))
      (fun st => st.2.1 - st.1) from (1, n, 0, 0) with ⟨lo, hi, mid_t, q_t⟩
    · have hd : 2 ≤ hi - lo := by wr_omega
      have hdm1_pos : 0 < hi - lo - 1 := by wr_omega
      wr_set mid := lo + (hi - lo) / 2
      have hmid_gt : lo < mid := by dsimp [mid]; wr_omega
      have hmid_lt : mid < hi := by dsimp [mid]; wr_omega
      have hmid_pos : 0 < mid := by wr_omega
      have hmid_fit : mid < 2 ^ w := by wr_omega
      have hq_fit : n / mid < 2 ^ w := (Nat.div_le_self n mid).trans_lt hn
      have hsz_drop_l : Nat.size (hi - mid - 1) < Nat.size (hi - lo - 1) := by
        have hle : hi - mid - 1 ≤ (hi - lo - 1) / 2 := by dsimp [mid]; wr_omega
        exact (Nat.size_le_size hle).trans_lt (size_div_two_lt hdm1_pos)
      have hsz_drop_r : Nat.size (mid - lo - 1) < Nat.size (hi - lo - 1) := by
        have hle : mid - lo - 1 ≤ (hi - lo - 1) / 2 := by dsimp [mid]; wr_omega
        exact (Nat.size_le_size hle).trans_lt (size_div_two_lt hdm1_pos)
      sep_step -- mid := lo + (hi - lo) / 2
      have hmid_eq : mid_1 = mid := hmid_1
      sep_step -- q := n / mid
      sep_step -- if q < mid
      · have hgt : n < mid * mid := by
          by_contra hle
          have h1 : mid * mid ≤ n := by wr_omega
          have h2 : mid ≤ n / mid := (Nat.le_div_iff_mul_le hmid_pos).mpr h1
          rw [hmid_eq] at hcond_2
          exact Nat.not_lt.mpr h2 hcond_2
        rw [hmid_eq]
        sep_run
      · rw [hmid_eq] at hcond_2
        have hle : mid * mid ≤ n := (Nat.le_div_iff_mul_le hmid_pos).mp hcond_2
        rw [hmid_eq]
        sep_run
    · have hhi_eq : hi = lo + 1 := by wr_omega
      have hsq : lo = Nat.sqrt n := by
        have hlt_sq : Nat.sqrt n < lo + 1 := Nat.sqrt_lt.mpr (by simpa [hhi_eq] using hinv_4)
        have hle_sq : lo ≤ Nat.sqrt n := Nat.le_sqrt.mpr hinv_3
        wr_omega
      sep_run

/-- Unpair `n`: returns `(Nat.unpair n).1` if `which = 0`, else `(Nat.unpair n).2`. -/
wram_def wramUnpair (sqrtP : ℕ) (n, which) {
  s := sqrtP(n)
  rem := n - s * s
  if rem < s {
    if which == 0 {
      return rem
    } else {
      return s
    }
  } else {
    if which == 0 {
      return s
    } else {
      return rem - s
    }
  }
}

def wramUnpairSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, which) args =>
    ⌜args = [n, which] ∧ n < 2 ^ w ∧ which < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    $ ((50 * (Nat.size n + 1) + 70 : ℕ) : ℤ)
  post := fun (n, which) args v =>
    ⌜args = [n, which] ∧ v = if which = 0 then (Nat.unpair n).1 else (Nat.unpair n).2⌝

theorem wramUnpair_meets {w : ℕ} {prog : Program} {f sqrtP : ℕ}
    (hp : prog.procs[f]? = some (wramUnpair sqrtP))
    (hSqrt : Meets w prog sqrtP (wramSqrtSpec w)) :
    Meets w prog f (wramUnpairSpec w) := by
  sep_enter ⟨n, which⟩ with hn hwhich hw2
  sep_step -- s := sqrtP(n)
  have hss : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hss_fit : Nat.sqrt n * Nat.sqrt n < 2 ^ w := hss.trans_lt hn
  have hrem_fit : n - Nat.sqrt n * Nat.sqrt n < 2 ^ w := (Nat.sub_le _ _).trans_lt hn
  sep_step -- rem := n - s * s
  subst hrem
  sep_step -- if rem < s
  · sep_step -- if which == 0
    · have hout : (if which = 0 then (Nat.unpair n).1 else (Nat.unpair n).2) =
          n - Nat.sqrt n * Nat.sqrt n := by
        rw [ite_eq_left hcond_1]; unfold Nat.unpair; dsimp only; rw [ite_eq_left hcond]
      sep_run
    · have hout : (if which = 0 then (Nat.unpair n).1 else (Nat.unpair n).2) = Nat.sqrt n := by
        rw [ite_eq_right hcond_1]; unfold Nat.unpair; dsimp only; rw [ite_eq_left hcond]
      sep_run
  · sep_step -- if which == 0
    · have hout : (if which = 0 then (Nat.unpair n).1 else (Nat.unpair n).2) = Nat.sqrt n := by
        rw [ite_eq_left hcond_1]; unfold Nat.unpair; dsimp only
        rw [ite_eq_right (show ¬ n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n by wr_omega)]
      sep_run
    · have hout : (if which = 0 then (Nat.unpair n).1 else (Nat.unpair n).2) =
          n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n := by
        rw [ite_eq_right hcond_1]; unfold Nat.unpair; dsimp only
        rw [ite_eq_right (show ¬ n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n by wr_omega)]
      sep_run

/-- Overflow-free capped Cantor/square pairing `Nat.pair a b`:
returns `Nat.pair a b + 1` if `Nat.pair a b ≤ cap`, else `0`. -/
wram_def wramPairCapped (a, b, cap) {
  if a < b {
    q := cap / b
    if q < b {
      return 0
    } else {
      bb := b * b
      if cap - bb < a {
        return 0
      } else {
        return bb + a + 1
      }
    }
  } else {
    if a == 0 {
      return 1
    } else {
      q := cap / a
      if q < a {
        return 0
      } else {
        aa := a * a
        if cap - aa < a {
          return 0
        } else {
          aaa := aa + a
          if cap - aaa < b {
            return 0
          } else {
            return aaa + b + 1
          }
        }
      }
    }
  }
}

def wramPairCappedSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, cap) args =>
    ⌜args = [a, b, cap] ∧ a ≤ cap ∧ b ≤ cap ∧ cap + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    $ (80 : ℤ)
  post := fun (a, b, cap) args v =>
    ⌜args = [a, b, cap] ∧ v = if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0⌝

theorem wramPairCapped_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some wramPairCapped) :
    Meets w prog f (wramPairCappedSpec w) := by
  sep_enter ⟨a, b, cap⟩ with ha hb hcap hw2
  sep_step -- if a < b
  · have hb_pos : 0 < b := by wr_omega
    have hpair : Nat.pair a b = b * b + a := by unfold Nat.pair; simp [hcond]
    sep_step -- q := cap / b
    sep_step -- if q < b
    · have hgt : ¬ Nat.pair a b ≤ cap := by
        rw [hpair]; intro hle
        have h1 : b * b ≤ cap := by wr_omega
        have h2 : b ≤ cap / b := (Nat.le_div_iff_mul_le hb_pos).mpr h1
        wr_omega
      have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = 0 := ite_eq_right hgt
      sep_run
    · have hbb_le : b * b ≤ cap := (Nat.le_div_iff_mul_le hb_pos).mp (by wr_omega)
      sep_step -- bb := b * b
      sep_step -- if cap - bb < a
      · have hgt : ¬ Nat.pair a b ≤ cap := by rw [hpair]; wr_omega
        have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = 0 := ite_eq_right hgt
        sep_run
      · have hle : Nat.pair a b ≤ cap := by rw [hpair]; wr_omega
        have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = b * b + a + 1 := by
          rw [ite_eq_left hle, hpair]
        sep_run
  · have hpair : Nat.pair a b = a * a + a + b := by
      unfold Nat.pair; simp [show ¬ a < b by wr_omega]
    sep_step -- if a == 0
    · have ha0 : a = 0 := by wr_omega
      have hb0 : b = 0 := by wr_omega
      have hp0 : Nat.pair a b = 0 := by rw [hpair, ha0, hb0]
      have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = 1 := by
        rw [hp0, ite_eq_left (Nat.zero_le cap)]
      sep_run
    · have ha_pos : 0 < a := by wr_omega
      sep_step -- q := cap / a
      sep_step -- if q < a
      · have hgt : ¬ Nat.pair a b ≤ cap := by
          rw [hpair]; intro hle
          have h1 : a * a ≤ cap := by wr_omega
          have h2 : a ≤ cap / a := (Nat.le_div_iff_mul_le ha_pos).mpr h1
          wr_omega
        have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = 0 := ite_eq_right hgt
        sep_run
      · have haa_le : a * a ≤ cap := (Nat.le_div_iff_mul_le ha_pos).mp (by wr_omega)
        sep_step -- aa := a * a
        sep_step -- if cap - aa < a
        · have hgt : ¬ Nat.pair a b ≤ cap := by rw [hpair]; wr_omega
          have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = 0 := ite_eq_right hgt
          sep_run
        · sep_step -- aaa := aa + a
          sep_step -- if cap - aaa < b
          · have hgt : ¬ Nat.pair a b ≤ cap := by rw [hpair]; wr_omega
            have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = 0 := ite_eq_right hgt
            sep_run
          · have hle : Nat.pair a b ≤ cap := by rw [hpair]; wr_omega
            have hout : (if Nat.pair a b ≤ cap then Nat.pair a b + 1 else 0) = a * a + a + b + 1 := by
              rw [ite_eq_left hle, hpair]
            sep_run

/-- Uncapped `Nat.pair a b` when the caller knows `Nat.pair a b < 2 ^ w`. -/
wram_def wramPair (a, b) {
  if a < b {
    return b * b + a
  } else {
    return a * a + a + b
  }
}

def wramPairSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args =>
    ⌜args = [a, b] ∧ Nat.pair a b < 2 ^ w ∧ 2 < 2 ^ w⌝ * $ (40 : ℤ)
  post := fun (a, b) args v =>
    ⌜args = [a, b] ∧ v = Nat.pair a b⌝

theorem wramPair_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some wramPair) :
    Meets w prog f (wramPairSpec w) := by
  sep_enter ⟨a, b⟩ with hpair hw2
  have ha_lt : a < 2 ^ w := (Nat.left_le_pair a b).trans_lt hpair
  have hb_lt : b < 2 ^ w := (Nat.right_le_pair a b).trans_lt hpair
  sep_step -- if a < b
  · have hp_eq : Nat.pair a b = b * b + a := by unfold Nat.pair; simp [hcond]
    sep_run
  · have hp_eq : Nat.pair a b = a * a + a + b := by
      unfold Nat.pair; simp [show ¬ a < b by wr_omega]
    sep_run

/-! ## Section 2: Flat bytecode compiler and pure capped stack machine -/

/-- Number of AST nodes in a `Nat.Partrec.Code`. -/
def codeSize : Nat.Partrec.Code → ℕ
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos : ∀ c : Nat.Partrec.Code, 0 < codeSize c
  | .zero | .succ | .left | .right => by simp [codeSize]
  | .pair _ _ | .comp _ _ | .prec _ _ | .rfind' _ => by unfold codeSize; wr_omega

/-- Compile a `Nat.Partrec.Code` rooted at node index `base` into 3-word records `[tag, a1, a2]`. -/
def compileCode : Nat.Partrec.Code → ℕ → List ℕ
  | .zero, _ => [0, 0, 0]
  | .succ, _ => [1, 0, 0]
  | .left, _ => [2, 0, 0]
  | .right, _ => [3, 0, 0]
  | .pair cf cg, base =>
      [4, base + 1, base + 1 + codeSize cf] ++
        compileCode cf (base + 1) ++ compileCode cg (base + 1 + codeSize cf)
  | .comp cf cg, base =>
      [5, base + 1, base + 1 + codeSize cf] ++
        compileCode cf (base + 1) ++ compileCode cg (base + 1 + codeSize cf)
  | .prec cf cg, base =>
      [6, base + 1, base + 1 + codeSize cf] ++
        compileCode cf (base + 1) ++ compileCode cg (base + 1 + codeSize cf)
  | .rfind' cf, base =>
      [7, base + 1, 0] ++ compileCode cf (base + 1)

/-- Flat bytecode array of `c` rooted at node `0`. -/
def codeArr (c : Nat.Partrec.Code) : List ℕ :=
  compileCode c 0

theorem compileCode_length (c : Nat.Partrec.Code) (base : ℕ) :
    (compileCode c base).length = 3 * codeSize c := by
  induction c generalizing base with
  | zero | succ | left | right => simp [compileCode, codeSize]
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
    simp only [compileCode, codeSize, List.length_append, List.length_cons, List.length_nil, ihf, ihg]
    wr_omega
  | rfind' cf ihf =>
    simp only [compileCode, codeSize, List.length_append, List.length_cons, List.length_nil, ihf]
    wr_omega

theorem codeArr_length (c : Nat.Partrec.Code) : (codeArr c).length = 3 * codeSize c :=
  compileCode_length c 0

/-- Structural predicate stating that bytecode array `prog` contains `compileCode c base`
starting at word index `3 * base`. -/
def CodePlaced (prog : List ℕ) (c : Nat.Partrec.Code) (base : ℕ) : Prop :=
  3 * (base + codeSize c) ≤ prog.length ∧
  ∀ i < 3 * codeSize c, prog.getD (3 * base + i) 0 = (compileCode c base).getD i 0

theorem codePlaced_self (c : Nat.Partrec.Code) : CodePlaced (codeArr c) c 0 := by
  refine ⟨by rw [codeArr_length]; wr_omega, fun i _ => by simp [codeArr]⟩

theorem codePlaced_head {prog : List ℕ} {c : Nat.Partrec.Code} {base : ℕ}
    (hp : CodePlaced prog c base) :
    prog.getD (3 * base) 0 = (compileCode c base).getD 0 0 ∧
    prog.getD (3 * base + 1) 0 = (compileCode c base).getD 1 0 ∧
    prog.getD (3 * base + 2) 0 = (compileCode c base).getD 2 0 := by
  have hpos := codeSize_pos c
  exact ⟨by simpa using hp.2 0 (by wr_omega), hp.2 1 (by wr_omega), hp.2 2 (by wr_omega)⟩

private lemma getD_append_right' {α : Type*} (l₁ l₂ : List α) {i : ℕ} (d : α)
    (h : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma getD_append_left' {α : Type*} (l₁ l₂ : List α) {i : ℕ} (d : α)
    (h : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem codePlaced_left {prog : List ℕ} {cf cg : Nat.Partrec.Code} {base : ℕ}
    (hp : CodePlaced prog (.pair cf cg) base ∨ CodePlaced prog (.comp cf cg) base ∨
          CodePlaced prog (.prec cf cg) base) :
    CodePlaced prog cf (base + 1) := by
  rcases hp with ⟨hlen, hget⟩ | ⟨hlen, hget⟩ | ⟨hlen, hget⟩
  all_goals
    refine ⟨by simp [codeSize] at hlen; wr_omega, fun i hi => ?_⟩
    have h1 := hget (3 + i) (by simp [codeSize]; wr_omega)
    rw [show 3 * (base + 1) + i = 3 * base + (3 + i) by wr_omega, h1]
    conv_lhs => unfold compileCode
    rw [List.append_assoc, getD_append_right' _ _ 0 (by simp)]
    simp only [List.length_cons, List.length_nil]
    rw [show 3 + i - (0 + 1 + 1 + 1) = i by wr_omega,
      getD_append_left' _ _ 0 (by rw [compileCode_length]; exact hi)]

theorem codePlaced_right {prog : List ℕ} {cf cg : Nat.Partrec.Code} {base : ℕ}
    (hp : CodePlaced prog (.pair cf cg) base ∨ CodePlaced prog (.comp cf cg) base ∨
          CodePlaced prog (.prec cf cg) base) :
    CodePlaced prog cg (base + 1 + codeSize cf) := by
  rcases hp with ⟨hlen, hget⟩ | ⟨hlen, hget⟩ | ⟨hlen, hget⟩
  all_goals
    refine ⟨by simp [codeSize] at hlen; wr_omega, fun i hi => ?_⟩
    have h1 := hget (3 + 3 * codeSize cf + i) (by simp [codeSize]; wr_omega)
    rw [show 3 * (base + 1 + codeSize cf) + i = 3 * base + (3 + 3 * codeSize cf + i) by wr_omega, h1]
    conv_lhs => unfold compileCode
    rw [getD_append_right' _ _ 0 (by simp [compileCode_length]; wr_omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, compileCode_length]
    rw [show 3 + 3 * codeSize cf + i - (0 + 1 + 1 + 1 + 3 * codeSize cf) = i by wr_omega]

theorem codePlaced_rfind {prog : List ℕ} {cf : Nat.Partrec.Code} {base : ℕ}
    (hp : CodePlaced prog (.rfind' cf) base) :
    CodePlaced prog cf (base + 1) := by
  refine ⟨by have := hp.1; simp [codeSize] at this; wr_omega, fun i hi => ?_⟩
  have h1 := hp.2 (3 + i) (by simp [codeSize]; wr_omega)
  rw [show 3 * (base + 1) + i = 3 * base + (3 + i) by wr_omega, h1]
  conv_lhs => unfold compileCode
  rw [getD_append_right' _ _ 0 (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3 + i - (0 + 1 + 1 + 1) = i by wr_omega]

/-- Validity of a bytecode array `prog` (every node tag is `< 8` and child node indices are `< nNodes`). -/
def CodeProgValid (prog : List ℕ) : Prop :=
  prog.length % 3 = 0 ∧ 0 < prog.length / 3 ∧
  ∀ idx < prog.length / 3,
    let tag := prog.getD (3 * idx) 0
    let a1 := prog.getD (3 * idx + 1) 0
    let a2 := prog.getD (3 * idx + 2) 0
    tag < 8 ∧ a1 < prog.length / 3 ∧ a2 < prog.length / 3

private lemma compileCode_bin_valid {tag base N : ℕ} {cf cg : Nat.Partrec.Code}
    (htag : tag < 8) (hN : base + (1 + codeSize cf + codeSize cg) ≤ N)
    (ihf : ∀ k < codeSize cf,
      (compileCode cf (base + 1)).getD (3 * k) 0 < 8 ∧
      (compileCode cf (base + 1)).getD (3 * k + 1) 0 < N ∧
      (compileCode cf (base + 1)).getD (3 * k + 2) 0 < N)
    (ihg : ∀ k < codeSize cg,
      (compileCode cg (base + 1 + codeSize cf)).getD (3 * k) 0 < 8 ∧
      (compileCode cg (base + 1 + codeSize cf)).getD (3 * k + 1) 0 < N ∧
      (compileCode cg (base + 1 + codeSize cf)).getD (3 * k + 2) 0 < N) :
    ∀ k < 1 + codeSize cf + codeSize cg,
      let L := [tag, base + 1, base + 1 + codeSize cf] ++
        compileCode cf (base + 1) ++ compileCode cg (base + 1 + codeSize cf)
      L.getD (3 * k) 0 < 8 ∧ L.getD (3 * k + 1) 0 < N ∧ L.getD (3 * k + 2) 0 < N := by
  have hszf := codeSize_pos cf
  have hszg := codeSize_pos cg
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · dsimp only
    simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨htag, by wr_omega, by wr_omega⟩
  · by_cases hlt : k - 1 < codeSize cf
    · have hih := ihf (k - 1) hlt
      have heq : ∀ r < 3,
          ([tag, base + 1, base + 1 + codeSize cf] ++
            compileCode cf (base + 1) ++ compileCode cg (base + 1 + codeSize cf)).getD (3 * k + r) 0 =
          (compileCode cf (base + 1)).getD (3 * (k - 1) + r) 0 := fun r hr => by
        rw [List.append_assoc, getD_append_right' _ _ 0 (by simp; wr_omega)]
        simp only [List.length_cons, List.length_nil]
        rw [show 3 * k + r - (0 + 1 + 1 + 1) = 3 * (k - 1) + r by wr_omega,
          getD_append_left' _ _ 0 (by rw [compileCode_length]; wr_omega)]
      dsimp only
      rw [show 3 * k = 3 * k + 0 by wr_omega, heq 0 (by wr_omega), heq 1 (by wr_omega), heq 2 (by wr_omega)]
      simpa using hih
    · have hlt2 : k - 1 - codeSize cf < codeSize cg := by wr_omega
      have hih := ihg (k - 1 - codeSize cf) hlt2
      have heq : ∀ r < 3,
          ([tag, base + 1, base + 1 + codeSize cf] ++
            compileCode cf (base + 1) ++ compileCode cg (base + 1 + codeSize cf)).getD (3 * k + r) 0 =
          (compileCode cg (base + 1 + codeSize cf)).getD (3 * (k - 1 - codeSize cf) + r) 0 := fun r hr => by
        rw [getD_append_right' _ _ 0 (by simp [compileCode_length]; wr_omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, compileCode_length]
        rw [show 3 * k + r - (0 + 1 + 1 + 1 + 3 * codeSize cf) = 3 * (k - 1 - codeSize cf) + r by wr_omega]
      dsimp only
      rw [show 3 * k = 3 * k + 0 by wr_omega, heq 0 (by wr_omega), heq 1 (by wr_omega), heq 2 (by wr_omega)]
      simpa using hih

private lemma compileCode_valid_aux (c : Nat.Partrec.Code) (base N : ℕ)
    (hN : base + codeSize c ≤ N) :
    ∀ k < codeSize c,
      let L := compileCode c base
      L.getD (3 * k) 0 < 8 ∧ L.getD (3 * k + 1) 0 < N ∧ L.getD (3 * k + 2) 0 < N := by
  induction c generalizing base with
  | zero | succ | left | right =>
    intro k hk
    have hk0 : k = 0 := by simp [codeSize] at hk; wr_omega
    subst hk0
    have hpos : 0 < N := by simp [codeSize] at hN; wr_omega
    simp [compileCode, hpos]
  | pair cf cg ihf ihg =>
    simp only [codeSize] at hN ⊢
    exact compileCode_bin_valid (by decide) hN (ihf (base + 1) (by wr_omega))
      (ihg (base + 1 + codeSize cf) (by wr_omega))
  | comp cf cg ihf ihg =>
    simp only [codeSize] at hN ⊢
    exact compileCode_bin_valid (by decide) hN (ihf (base + 1) (by wr_omega))
      (ihg (base + 1 + codeSize cf) (by wr_omega))
  | prec cf cg ihf ihg =>
    simp only [codeSize] at hN ⊢
    exact compileCode_bin_valid (by decide) hN (ihf (base + 1) (by wr_omega))
      (ihg (base + 1 + codeSize cf) (by wr_omega))
  | rfind' cf ihf =>
    intro k hk
    have hszf := codeSize_pos cf
    simp only [codeSize] at hN hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · dsimp only
      unfold compileCode
      simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    · have hlt : k - 1 < codeSize cf := by wr_omega
      have hih := ihf (base + 1) (by wr_omega) (k - 1) hlt
      have heq : ∀ r < 3, ([7, base + 1, 0] ++ compileCode cf (base + 1)).getD (3 * k + r) 0 =
          (compileCode cf (base + 1)).getD (3 * (k - 1) + r) 0 := fun r hr => by
        rw [getD_append_right' _ _ 0 (by simp; wr_omega)]
        simp only [List.length_cons, List.length_nil]
        rw [show 3 * k + r - (0 + 1 + 1 + 1) = 3 * (k - 1) + r by wr_omega]
      dsimp only [compileCode]
      rw [show 3 * k = 3 * k + 0 by wr_omega, heq 0 (by wr_omega), heq 1 (by wr_omega), heq 2 (by wr_omega)]
      simpa using hih

theorem codeArr_valid (c : Nat.Partrec.Code) : CodeProgValid (codeArr c) := by
  have hlen := codeArr_length c
  have hpos := codeSize_pos c
  refine ⟨by wr_omega, by wr_omega, fun idx hidx => ?_⟩
  have hidx' : idx < codeSize c := by wr_omega
  have h := compileCode_valid_aux c 0 (codeSize c) (by wr_omega) idx hidx'
  rw [hlen, Nat.mul_div_right _ (by decide)]
  exact h

theorem codeArr_entries_lt (c : Nat.Partrec.Code) :
    ∀ v ∈ codeArr c, v < max 8 (codeSize c) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hlen := codeArr_length c
  have hval := codeArr_valid c
  have hq : i / 3 < codeSize c := by wr_omega
  have hv' := hval.2.2 (i / 3) (by rw [hlen]; wr_omega)
  rw [hlen, Nat.mul_div_right _ (by decide)] at hv'
  have hget : (codeArr c)[i]'hi = (codeArr c).getD i 0 := (List.getD_eq_getElem _ 0 hi).symm
  rw [hget]
  have hr : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by wr_omega
  rcases hr with hr | hr | hr
  · rw [show i = 3 * (i / 3) by wr_omega]; exact lt_of_lt_of_le hv'.1 (le_max_left _ _)
  · rw [show i = 3 * (i / 3) + 1 by wr_omega]; exact lt_of_lt_of_le hv'.2.1 (le_max_right _ _)
  · rw [show i = 3 * (i / 3) + 2 by wr_omega]; exact lt_of_lt_of_le hv'.2.2 (le_max_right _ _)

/-- A stack frame `(node, phase, arg, aux1, aux2)`. -/
abbrev MFrame := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Machine state `(mode, retVal, stack)`:
- `mode = 0`: enter top frame `(node, 0, arg, 0, 0)`,
- `mode = 1`: deliver `retVal` to top frame (or halt with `mode = 2` if stack is empty),
- `mode = 2`: halted with result `retVal`,
- `mode = 3`: failed (cap exceeded). -/
abbrev MState := ℕ × ℕ × List MFrame

/-- Single transition step of the capped bytecode stack machine. -/
def stepMachine (prog : List ℕ) (cap : ℕ) (st : MState) : MState :=
  let mode := st.1
  let retVal := st.2.1
  let stack := st.2.2
  if mode = 0 then
    match stack with
    | [] => (3, 0, [])
    | (node, _, arg, _, _) :: rest =>
      let tag := prog.getD (3 * node) 0
      let a1 := prog.getD (3 * node + 1) 0
      if tag = 0 then (1, 0, rest)
      else if tag = 1 then
        if arg < cap then (1, arg + 1, rest) else (3, 0, stack)
      else if tag = 2 then (1, (Nat.unpair arg).1, rest)
      else if tag = 3 then (1, (Nat.unpair arg).2, rest)
      else if tag = 4 then
        if stack.length < cap then
          (0, retVal, (a1, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest)
        else (3, 0, stack)
      else if tag = 5 then
        let a2 := prog.getD (3 * node + 2) 0
        if stack.length < cap then
          (0, retVal, (a2, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest)
        else (3, 0, stack)
      else if tag = 6 then
        let a := (Nat.unpair arg).1
        let n := (Nat.unpair arg).2
        if stack.length < cap then
          (0, retVal, (a1, 0, a, 0, 0) :: (node, 1, n, a, 0) :: rest)
        else (3, 0, stack)
      else if tag = 7 then
        let a := (Nat.unpair arg).1
        let m := (Nat.unpair arg).2
        if stack.length < cap then
          (0, retVal, (a1, 0, arg, 0, 0) :: (node, 1, m, a, 0) :: rest)
        else (3, 0, stack)
      else (3, 0, stack)
  else if mode = 1 then
    match stack with
    | [] => (2, retVal, [])
    | (node, phase, arg, aux1, aux2) :: rest =>
      let tag := prog.getD (3 * node) 0
      let a1 := prog.getD (3 * node + 1) 0
      let a2 := prog.getD (3 * node + 2) 0
      if tag = 4 then
        if phase = 1 then
          if stack.length < cap then
            (0, retVal, (a2, 0, arg, 0, 0) :: (node, 2, arg, retVal, 0) :: rest)
          else (3, 0, stack)
        else
          if Nat.pair aux1 retVal ≤ cap then (1, Nat.pair aux1 retVal, rest)
          else (3, 0, stack)
      else if tag = 5 then
        (0, retVal, (a1, 0, retVal, 0, 0) :: rest)
      else if tag = 6 then
        if aux2 = arg then (1, retVal, rest)
        else
          let p1 := Nat.pair aux2 retVal
          if p1 ≤ cap then
            let p2 := Nat.pair aux1 p1
            if p2 ≤ cap then
              if stack.length < cap then
                (0, retVal, (a2, 0, p2, 0, 0) :: (node, 1, arg, aux1, aux2 + 1) :: rest)
              else (3, 0, stack)
            else (3, 0, stack)
          else (3, 0, stack)
      else if tag = 7 then
        if retVal = 0 then (1, arg, rest)
        else if arg < cap then
          let m' := arg + 1
          let p := Nat.pair aux1 m'
          if p ≤ cap then
            if stack.length < cap then
              (0, retVal, (a1, 0, p, 0, 0) :: (node, 1, m', aux1, 0) :: rest)
            else (3, 0, stack)
          else (3, 0, stack)
        else (3, 0, stack)
      else (3, 0, stack)
  else st

/-- Initial machine state for running node `0` on input `x`. -/
def initMState (x : ℕ) : MState :=
  (0, 0, [(0, 0, x, 0, 0)])

/-- Run `cap` steps of `stepMachine prog cap` from `initMState x`, returning `some retVal`
iff `1 ≤ cap`, `x ≤ cap`, and the machine reaches halted success (`mode = 2`). -/
def runMachine (prog : List ℕ) (cap x : ℕ) : Option ℕ :=
  if 1 ≤ cap ∧ x ≤ cap then
    let fin := (stepMachine prog cap)^[cap] (initMState x)
    if fin.1 = 2 then some fin.2.1 else none
  else none

theorem stepMachine_mode2 (prog : List ℕ) (cap retVal : ℕ) (stack : List MFrame) :
    stepMachine prog cap (2, retVal, stack) = (2, retVal, stack) := by
  simp [stepMachine]

theorem stepMachine_mode3 (prog : List ℕ) (cap retVal : ℕ) (stack : List MFrame) :
    stepMachine prog cap (3, retVal, stack) = (3, retVal, stack) := by
  simp [stepMachine]

theorem iterate_stepMachine_mode2 (prog : List ℕ) (cap n retVal : ℕ) (stack : List MFrame) :
    (stepMachine prog cap)^[n] (2, retVal, stack) = (2, retVal, stack) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, stepMachine_mode2]

theorem iterate_stepMachine_mode3 (prog : List ℕ) (cap n retVal : ℕ) (stack : List MFrame) :
    (stepMachine prog cap)^[n] (3, retVal, stack) = (3, retVal, stack) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, stepMachine_mode3]

/-- Monotonicity of a single step in `cap`: any non-failing step at `cap₁` produces the exact
same next state at every `cap₂ ≥ cap₁`. -/
theorem stepMachine_mono {prog : List ℕ} {cap₁ cap₂ : ℕ} (hle : cap₁ ≤ cap₂) {st : MState}
    (hne3 : (stepMachine prog cap₁ st).1 ≠ 3) :
    stepMachine prog cap₂ st = stepMachine prog cap₁ st := by
  rcases st with ⟨mode, retVal, stack⟩
  unfold stepMachine at hne3 ⊢
  dsimp only at hne3 ⊢
  by_cases hm0 : mode = 0
  · simp only [hm0, ↓reduceIte] at hne3 ⊢
    cases stack with
    | nil => simp at hne3
    | cons fr rest =>
      rcases fr with ⟨node, phase, arg, aux1, aux2⟩
      dsimp only at hne3 ⊢
      wr_set tag := prog.getD (3 * node) 0
      by_cases h0 : tag = 0
      · simp [h0]
      by_cases h1 : tag = 1
      · simp only [h0, h1, ↓reduceIte] at hne3 ⊢
        by_cases hc : arg < cap₁
        · simp [hc, show arg < cap₂ by wr_omega]
        · simp [hc] at hne3
      by_cases h2 : tag = 2
      · simp [h0, h1, h2]
      by_cases h3 : tag = 3
      · simp [h0, h1, h2, h3]
      by_cases h4 : tag = 4
      · simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hne3 ⊢
        by_cases hc : (rest.length + 1) < cap₁
        · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
        · simp [hc] at hne3
      by_cases h5 : tag = 5
      · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte] at hne3 ⊢
        by_cases hc : (rest.length + 1) < cap₁
        · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
        · simp [hc] at hne3
      by_cases h6 : tag = 6
      · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte] at hne3 ⊢
        by_cases hc : (rest.length + 1) < cap₁
        · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
        · simp [hc] at hne3
      by_cases h7 : tag = 7
      · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] at hne3 ⊢
        by_cases hc : (rest.length + 1) < cap₁
        · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
        · simp [hc] at hne3
      · simp [h0, h1, h2, h3, h4, h5, h6, h7] at hne3
  · simp only [hm0, ↓reduceIte] at hne3 ⊢
    by_cases hm1 : mode = 1
    · simp only [hm1, ↓reduceIte] at hne3 ⊢
      cases stack with
      | nil => rfl
      | cons fr rest =>
        rcases fr with ⟨node, phase, arg, aux1, aux2⟩
        dsimp only at hne3 ⊢
        wr_set tag := prog.getD (3 * node) 0
        by_cases h4 : tag = 4
        · simp only [h4, ↓reduceIte] at hne3 ⊢
          by_cases hp : phase = 1
          · simp only [hp, ↓reduceIte] at hne3 ⊢
            by_cases hc : (rest.length + 1) < cap₁
            · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
            · simp [hc] at hne3
          · simp only [hp, ↓reduceIte] at hne3 ⊢
            by_cases hc : Nat.pair aux1 retVal ≤ cap₁
            · simp [hc, show Nat.pair aux1 retVal ≤ cap₂ by wr_omega]
            · simp [hc] at hne3
        by_cases h5 : tag = 5
        · simp [h4, h5]
        by_cases h6 : tag = 6
        · simp only [h4, h5, h6, ↓reduceIte] at hne3 ⊢
          by_cases he : aux2 = arg
          · simp [he]
          · simp only [he, ↓reduceIte] at hne3 ⊢
            by_cases hp1 : Nat.pair aux2 retVal ≤ cap₁
            · simp only [hp1, ↓reduceIte, show Nat.pair aux2 retVal ≤ cap₂ by wr_omega] at hne3 ⊢
              by_cases hp2 : Nat.pair aux1 (Nat.pair aux2 retVal) ≤ cap₁
              · simp only [hp2, ↓reduceIte, show Nat.pair aux1 (Nat.pair aux2 retVal) ≤ cap₂ by wr_omega] at hne3 ⊢
                by_cases hc : (rest.length + 1) < cap₁
                · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
                · simp [hc] at hne3
              · simp [hp2] at hne3
            · simp [hp1] at hne3
        by_cases h7 : tag = 7
        · simp only [h4, h5, h6, h7, ↓reduceIte] at hne3 ⊢
          by_cases hz : retVal = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte] at hne3 ⊢
            by_cases ha : arg < cap₁
            · simp only [ha, ↓reduceIte, show arg < cap₂ by wr_omega] at hne3 ⊢
              by_cases hp : Nat.pair aux1 (arg + 1) ≤ cap₁
              · simp only [hp, ↓reduceIte, show Nat.pair aux1 (arg + 1) ≤ cap₂ by wr_omega] at hne3 ⊢
                by_cases hc : (rest.length + 1) < cap₁
                · simp [hc, show rest.length + 1 < cap₂ by wr_omega]
                · simp [hc] at hne3
              · simp [hp] at hne3
            · simp [ha] at hne3
        · simp [h4, h5, h6, h7] at hne3
    · simp only [hm1, ↓reduceIte]

/-- Monotonicity of `runMachine` in `cap`. -/
theorem runMachine_mono {prog : List ℕ} {cap₁ cap₂ x y : ℕ} (hle : cap₁ ≤ cap₂)
    (h : runMachine prog cap₁ x = some y) :
    runMachine prog cap₂ x = some y := by
  unfold runMachine at h ⊢
  dsimp only at h ⊢
  by_cases h1 : 1 ≤ cap₁ ∧ x ≤ cap₁
  · rw [if_pos h1] at h
    by_cases h2 : ((stepMachine prog cap₁)^[cap₁] (initMState x)).1 = 2
    · rw [if_pos h2] at h
      simp only [Option.some.injEq] at h
      have hiter : ∀ k ≤ cap₁,
          (stepMachine prog cap₂)^[k] (initMState x) = (stepMachine prog cap₁)^[k] (initMState x) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by wr_omega)]
          apply stepMachine_mono hle
          intro hfail
          have hstay : ((stepMachine prog cap₁)^[cap₁] (initMState x)).1 = 3 := by
            have hadd : cap₁ = (cap₁ - (j + 1)) + (j + 1) := by wr_omega
            conv_lhs => arg 1; arg 2; rw [hadd]
            rw [Function.iterate_add_apply, Function.iterate_succ_apply']
            wr_set s := stepMachine prog cap₁ ((stepMachine prog cap₁)^[j] (initMState x))
            have hs : s = (3, s.2.1, s.2.2) := by
              rcases s with ⟨m, r, sk⟩; dsimp only at hfail; subst hfail; rfl
            rw [hs, iterate_stepMachine_mode3]
          wr_omega
      have hfin := hiter cap₁ le_rfl
      have hfin2 : (stepMachine prog cap₂)^[cap₂] (initMState x) =
          (stepMachine prog cap₁)^[cap₁] (initMState x) := by
        have hadd2 : cap₂ = (cap₂ - cap₁) + cap₁ := by wr_omega
        conv_lhs => arg 2; rw [hadd2]
        rw [Function.iterate_add_apply, hfin]
        wr_set s := (stepMachine prog cap₁)^[cap₁] (initMState x)
        have hs : s = (2, s.2.1, s.2.2) := by
          rcases s with ⟨m, r, sk⟩; dsimp only at h2; subst h2; rfl
        rw [hs, iterate_stepMachine_mode2]
      rw [if_pos ⟨by wr_omega, by wr_omega⟩, hfin2, if_pos h2, h]
    · rw [if_neg h2] at h; cases h
  · rw [if_neg h1] at h; cases h

/-- Completeness of `stepMachine` on a placed subcode `c`: if `y ∈ c.evaln k x`, then there exist
`cap₀` and `steps` such that for every `cap ≥ cap₀` and every untouched suffix stack `rest` with
`rest.length + cap₀ ≤ cap`, running `steps` steps from `(0, rv, (base, 0, x, 0, 0) :: rest)`
reaches `(1, y, rest)`. -/
private theorem execFrame_complete {prog : List ℕ} :
    ∀ (k : ℕ) (c : Nat.Partrec.Code) (base x y : ℕ),
      CodePlaced prog c base → y ∈ c.evaln k x →
      ∃ cap₀ steps : ℕ, ∀ (cap : ℕ) (rv : ℕ) (rest : List MFrame),
        cap₀ ≤ cap → rest.length + cap₀ ≤ cap →
        (stepMachine prog cap)^[steps] (0, rv, (base, 0, x, 0, 0) :: rest) = (1, y, rest) := by
  intro k
  induction k with
  | zero => intro c base x y _ h; simp [Nat.Partrec.Code.evaln] at h
  | succ k ihk =>
    intro c
    induction c with
    | zero =>
      intro base x y hp h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, hy⟩ := h; subst hy
      refine ⟨1, 1, fun cap rv rest _ _ => ?_⟩
      have h0 := (codePlaced_head hp).1
      simp only [compileCode, List.getD_cons_zero] at h0
      simp [stepMachine, ← List.getD_eq_getElem?_getD, h0]
    | succ =>
      intro base x y hp h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, hy⟩ := h; subst hy
      refine ⟨x + 1, 1, fun cap rv rest hcap _ => ?_⟩
      have h0 := (codePlaced_head hp).1
      simp only [compileCode, List.getD_cons_zero] at h0
      simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, show x < cap by wr_omega]
    | left =>
      intro base x y hp h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, hy⟩ := h; subst hy
      refine ⟨1, 1, fun cap rv rest _ _ => ?_⟩
      have h0 := (codePlaced_head hp).1
      simp only [compileCode, List.getD_cons_zero] at h0
      simp [stepMachine, ← List.getD_eq_getElem?_getD, h0]
    | right =>
      intro base x y hp h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, hy⟩ := h; subst hy
      refine ⟨1, 1, fun cap rv rest _ _ => ?_⟩
      have h0 := (codePlaced_head hp).1
      simp only [compileCode, List.getD_cons_zero] at h0
      simp [stepMachine, ← List.getD_eq_getElem?_getD, h0]
    | pair cf cg ihf ihg =>
      intro base x y hp h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Seq.seq, Functor.map,
        Option.map_eq_map, Option.bind_eq_some_iff, Option.guard_eq_some', Option.map_eq_some_iff] at h
      obtain ⟨_, _, ffn, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := h
      obtain ⟨cap1, st1, h1⟩ := ihf (base + 1) x a (codePlaced_left (Or.inl hp)) ha
      obtain ⟨cap2, st2, h2⟩ := ihg (base + 1 + codeSize cf) x b (codePlaced_right (Or.inl hp)) hb
      refine ⟨max (max cap1 cap2 + 2) (Nat.pair a b + 1), 1 + st1 + 1 + st2 + 1,
        fun cap rv rest hcap hlen => ?_⟩
      have ⟨h0, ha1, ha2⟩ := codePlaced_head hp
      simp only [compileCode, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 ha1 ha2
      have hs0 : stepMachine prog cap (0, rv, (base, 0, x, 0, 0) :: rest) =
          (0, rv, (base + 1, 0, x, 0, 0) :: (base, 1, x, 0, 0) :: rest) := by
        simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha1, show rest.length + 1 < cap by wr_omega]
      have hs1 := h1 cap rv ((base, 1, x, 0, 0) :: rest) (by wr_omega) (by simp; wr_omega)
      have hs2 : stepMachine prog cap (1, a, (base, 1, x, 0, 0) :: rest) =
          (0, a, (base + 1 + codeSize cf, 0, x, 0, 0) :: (base, 2, x, a, 0) :: rest) := by
        simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha2, show rest.length + 1 < cap by wr_omega]
      have hs3 := h2 cap a ((base, 2, x, a, 0) :: rest) (by wr_omega) (by simp; wr_omega)
      have hs4 : stepMachine prog cap (1, b, (base, 2, x, a, 0) :: rest) =
          (1, Nat.pair a b, rest) := by
        simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, show Nat.pair a b ≤ cap by wr_omega]
      rw [show 1 + st1 + 1 + st2 + 1 = 1 + (st2 + (1 + (st1 + 1))) by wr_omega]
      simp only [Function.iterate_add_apply, Function.iterate_one]
      rw [hs0, hs1, hs2, hs3, hs4]
    | comp cf cg ihf ihg =>
      intro base x y hp h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some'] at h
      obtain ⟨_, _, z, hz, hy⟩ := h
      obtain ⟨cap1, st1, h1⟩ := ihg (base + 1 + codeSize cf) x z (codePlaced_right (Or.inr (Or.inl hp))) hz
      obtain ⟨cap2, st2, h2⟩ := ihf (base + 1) z y (codePlaced_left (Or.inr (Or.inl hp))) hy
      refine ⟨max cap1 cap2 + 2, 1 + st1 + 1 + st2, fun cap rv rest hcap hlen => ?_⟩
      have ⟨h0, ha1, ha2⟩ := codePlaced_head hp
      simp only [compileCode, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 ha1 ha2
      have hs0 : stepMachine prog cap (0, rv, (base, 0, x, 0, 0) :: rest) =
          (0, rv, (base + 1 + codeSize cf, 0, x, 0, 0) :: (base, 1, x, 0, 0) :: rest) := by
        simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha2, show rest.length + 1 < cap by wr_omega]
      have hs1 := h1 cap rv ((base, 1, x, 0, 0) :: rest) (by wr_omega) (by simp; wr_omega)
      have hs2 : stepMachine prog cap (1, z, (base, 1, x, 0, 0) :: rest) =
          (0, z, (base + 1, 0, z, 0, 0) :: rest) := by
        simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha1]
      have hs3 := h2 cap z rest (by wr_omega) (by wr_omega)
      rw [show 1 + st1 + 1 + st2 = st2 + (1 + (st1 + 1)) by wr_omega]
      simp only [Function.iterate_add_apply, Function.iterate_one]
      rw [hs0, hs1, hs2, hs3]
    | prec cf cg ihf ihg =>
      intro base x y hp h
      have ⟨h0, ha1, ha2⟩ := codePlaced_head hp
      simp only [compileCode, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 ha1 ha2
      have hsub : ∀ n : ℕ, ∀ (k' : ℕ) (a y' : ℕ), k' ≤ k + 1 →
          y' ∈ (Nat.Partrec.Code.prec cf cg).evaln k' (Nat.pair a n) →
          ∃ cap₀ steps : ℕ, ∀ (cap : ℕ) (rv : ℕ) (rest : List MFrame),
            cap₀ ≤ cap → rest.length + cap₀ ≤ cap →
            (stepMachine prog cap)^[steps] (0, rv, (base, 0, Nat.pair a n, 0, 0) :: rest) =
              (1, y', rest) := by
        suffices hloop : ∀ (n m : ℕ) (k' a y' : ℕ), k' ≤ k + 1 →
            y' ∈ (Nat.Partrec.Code.prec cf cg).evaln k' (Nat.pair a n) →
            ∃ cap₀ steps : ℕ, ∀ (cap rv : ℕ) (rest : List MFrame),
              cap₀ ≤ cap → rest.length + cap₀ ≤ cap →
              (stepMachine prog cap)^[steps]
                (0, rv, (base + 1, 0, a, 0, 0) :: (base, 1, n + m, a, 0) :: rest) =
                (1, y', (base, 1, n + m, a, n) :: rest) by
          intro n k' a y' hk' hy'
          obtain ⟨cap₀, steps, hrun⟩ := hloop n 0 k' a y' hk' hy'
          refine ⟨cap₀ + 2, 1 + steps + 1, fun cap rv rest hcap hlen => ?_⟩
          have hs0 : stepMachine prog cap (0, rv, (base, 0, Nat.pair a n, 0, 0) :: rest) =
              (0, rv, (base + 1, 0, a, 0, 0) :: (base, 1, n, a, 0) :: rest) := by
            simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha1, Nat.unpair_pair,
              show rest.length + 1 < cap by wr_omega]
          have hs1 := hrun cap rv rest (by wr_omega) (by wr_omega)
          simp only [Nat.add_zero] at hs1
          have hs2 : stepMachine prog cap (1, y', (base, 1, n, a, n) :: rest) = (1, y', rest) := by
            simp [stepMachine, ← List.getD_eq_getElem?_getD, h0]
          rw [show 1 + steps + 1 = 1 + (steps + 1) by wr_omega]
          simp only [Function.iterate_add_apply, Function.iterate_one]
          rw [hs0, hs1, hs2]
        intro n
        induction n with
        | zero =>
          intro m k' a y' hk' hy'
          cases k' with
          | zero => simp [Nat.Partrec.Code.evaln] at hy'
          | succ k'' =>
            simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair, Option.mem_def,
              bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at hy'
            obtain ⟨_, _, hy''⟩ := hy'
            have hy_mono : y' ∈ cf.evaln (k + 1) a :=
              Nat.Partrec.Code.evaln_mono (by wr_omega) hy''
            obtain ⟨cap1, st1, h1⟩ := ihf (base + 1) a y' (codePlaced_left (Or.inr (Or.inr hp))) hy_mono
            refine ⟨cap1 + 2, st1, fun cap rv rest hcap hlen => ?_⟩
            exact h1 cap rv ((base, 1, 0 + m, a, 0) :: rest) (by wr_omega) (by simp; wr_omega)
        | succ n ihn =>
          intro m k' a y' hk' hy'
          cases k' with
          | zero => simp [Nat.Partrec.Code.evaln] at hy'
          | succ k'' =>
            simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair, Option.mem_def,
              bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at hy'
            obtain ⟨_, _, v, hv, hgy⟩ := hy'
            obtain ⟨cap1, st1, h1⟩ := ihn (m + 1) k'' a v (by wr_omega) hv
            have hgy_mono : y' ∈ cg.evaln (k + 1) (Nat.pair a (Nat.pair n v)) :=
              Nat.Partrec.Code.evaln_mono (by wr_omega) hgy
            obtain ⟨cap2, st2, h2⟩ := ihg (base + 1 + codeSize cf) (Nat.pair a (Nat.pair n v)) y'
              (codePlaced_right (Or.inr (Or.inr hp))) hgy_mono
            refine ⟨max (max cap1 cap2 + 2) (Nat.pair a (Nat.pair n v) + 1), st1 + 1 + st2,
              fun cap rv rest hcap hlen => ?_⟩
            have hs1 := h1 cap rv rest (by wr_omega) (by wr_omega)
            rw [show n + (m + 1) = (n + 1) + m by wr_omega] at hs1
            have hp1_le : Nat.pair n v ≤ cap :=
              (Nat.right_le_pair a (Nat.pair n v)).trans (by wr_omega)
            have hp2_le : Nat.pair a (Nat.pair n v) ≤ cap := by wr_omega
            have hs2 : stepMachine prog cap (1, v, (base, 1, n + 1 + m, a, n) :: rest) =
                (0, v, (base + 1 + codeSize cf, 0, Nat.pair a (Nat.pair n v), 0, 0) ::
                  (base, 1, n + 1 + m, a, n + 1) :: rest) := by
              simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha2,
                show n ≠ n + 1 + m by wr_omega, hp1_le, hp2_le, show rest.length + 1 < cap by wr_omega]
            have hs3 := h2 cap v ((base, 1, n + 1 + m, a, n + 1) :: rest) (by wr_omega) (by simp; wr_omega)
            rw [show st1 + 1 + st2 = st2 + (1 + st1) by wr_omega]
            simp only [Function.iterate_add_apply, Function.iterate_one]
            rw [hs1, hs2, hs3]
      have hx : x = Nat.pair x.unpair.1 x.unpair.2 := (Nat.pair_unpair x).symm
      rw [hx] at h ⊢
      exact hsub x.unpair.2 (k + 1) x.unpair.1 y le_rfl h
    | rfind' cf ihf =>
      intro base x y hp h
      have ⟨h0, ha1, _⟩ := codePlaced_head hp
      simp only [compileCode, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 ha1
      have hsub : ∀ k' a m y', k' ≤ k + 1 →
          y' ∈ (Nat.Partrec.Code.rfind' cf).evaln k' (Nat.pair a m) →
          ∃ cap₀ steps : ℕ, ∀ (cap rv : ℕ) (rest : List MFrame),
            cap₀ ≤ cap → rest.length + cap₀ ≤ cap →
            (stepMachine prog cap)^[steps] (0, rv, (base, 0, Nat.pair a m, 0, 0) :: rest) =
              (1, y', rest) := by
        suffices hloop : ∀ k' a m y', k' ≤ k + 1 →
            y' ∈ (Nat.Partrec.Code.rfind' cf).evaln k' (Nat.pair a m) →
            ∃ cap₀ steps : ℕ, ∀ (cap rv : ℕ) (rest : List MFrame),
              cap₀ ≤ cap → rest.length + cap₀ ≤ cap →
              (stepMachine prog cap)^[steps]
                (0, rv, (base + 1, 0, Nat.pair a m, 0, 0) :: (base, 1, m, a, 0) :: rest) =
                (1, y', rest) by
          intro k' a m y' hk' hy'
          obtain ⟨cap₀, steps, hrun⟩ := hloop k' a m y' hk' hy'
          refine ⟨cap₀ + 2, 1 + steps, fun cap rv rest hcap hlen => ?_⟩
          have hs0 : stepMachine prog cap (0, rv, (base, 0, Nat.pair a m, 0, 0) :: rest) =
              (0, rv, (base + 1, 0, Nat.pair a m, 0, 0) :: (base, 1, m, a, 0) :: rest) := by
            simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha1, Nat.unpair_pair,
              show rest.length + 1 < cap by wr_omega]
          rw [show 1 + steps = steps + 1 by wr_omega, Function.iterate_add_apply, Function.iterate_one,
            hs0]
          exact hrun cap rv rest (by wr_omega) (by wr_omega)
        intro k'
        induction k' with
        | zero => intro a m y' _ h'; simp [Nat.Partrec.Code.evaln] at h'
        | succ k'' ihk' =>
          intro a m y' hk' h'
          simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair, Option.mem_def,
            bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at h'
          obtain ⟨_, _, v, hv, hbranch⟩ := h'
          have hv_mono : v ∈ cf.evaln (k + 1) (Nat.pair a m) :=
            Nat.Partrec.Code.evaln_mono (by wr_omega) hv
          obtain ⟨cap1, st1, h1⟩ := ihf (base + 1) (Nat.pair a m) v (codePlaced_rfind hp) hv_mono
          by_cases hv0 : v = 0
          · subst hv0
            simp only [↓reduceIte, pure, Option.pure_def, Option.some.injEq] at hbranch
            subst hbranch
            refine ⟨cap1 + 2, st1 + 1, fun cap rv rest hcap hlen => ?_⟩
            have hs1 := h1 cap rv ((base, 1, m, a, 0) :: rest) (by wr_omega) (by simp; wr_omega)
            have hs2 : stepMachine prog cap (1, 0, (base, 1, m, a, 0) :: rest) = (1, m, rest) := by
              simp [stepMachine, ← List.getD_eq_getElem?_getD, h0]
            rw [show st1 + 1 = 1 + st1 by wr_omega, Function.iterate_add_apply, Function.iterate_one,
              hs1, hs2]
          · simp only [hv0, ↓reduceIte] at hbranch
            obtain ⟨cap2, st2, h2⟩ := ihk' a (m + 1) y' (by wr_omega) hbranch
            refine ⟨max (max cap1 cap2 + 2) (max (m + 1) (Nat.pair a (m + 1) + 1)), st1 + 1 + st2,
              fun cap rv rest hcap hlen => ?_⟩
            have hs1 := h1 cap rv ((base, 1, m, a, 0) :: rest) (by wr_omega) (by simp; wr_omega)
            have hs2 : stepMachine prog cap (1, v, (base, 1, m, a, 0) :: rest) =
                (0, v, (base + 1, 0, Nat.pair a (m + 1), 0, 0) :: (base, 1, m + 1, a, 0) :: rest) := by
              simp [stepMachine, ← List.getD_eq_getElem?_getD, h0, ha1, hv0, show m < cap by wr_omega,
                show Nat.pair a (m + 1) ≤ cap by wr_omega, show rest.length + 1 < cap by wr_omega]
            have hs3 := h2 cap v rest (by wr_omega) (by wr_omega)
            rw [show st1 + 1 + st2 = st2 + (1 + st1) by wr_omega]
            simp only [Function.iterate_add_apply, Function.iterate_one]
            rw [hs1, hs2, hs3]
      have hx : x = Nat.pair x.unpair.1 x.unpair.2 := (Nat.pair_unpair x).symm
      rw [hx] at h ⊢
      exact hsub (k + 1) x.unpair.1 x.unpair.2 y le_rfl h

/-- Completeness of `runMachine` for every `c : Nat.Partrec.Code` and total `f : ℕ → ℕ`. -/
theorem runMachine_complete {c : Nat.Partrec.Code} {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    ∃ cap₀, ∀ cap ≥ cap₀, runMachine (codeArr c) cap x = some (f x) := by
  have hmem : f x ∈ c.eval x := by rw [hc x]; exact Part.mem_some (f x)
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
  obtain ⟨cap₀, steps, hrun⟩ := execFrame_complete k c 0 x (f x) (codePlaced_self c) hk
  refine ⟨max (max cap₀ (steps + 1)) (max 1 x), fun cap hcap => ?_⟩
  have h1 := hrun cap 0 [] (by wr_omega) (by simp; wr_omega)
  have h2 : stepMachine (codeArr c) cap (1, f x, []) = (2, f x, []) := by
    simp [stepMachine]
  have hfin : (stepMachine (codeArr c) cap)^[cap] (initMState x) = (2, f x, []) := by
    have hadd : cap = (cap - (steps + 1)) + (1 + steps) := by wr_omega
    conv_lhs => arg 2; rw [hadd]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    unfold initMState
    rw [h1, h2, iterate_stepMachine_mode2]
  unfold runMachine
  rw [if_pos ⟨by wr_omega, by wr_omega⟩, hfin]
  rfl

/-- Soundness of `runMachine` for any total computable function `f` with code `c`. -/
theorem runMachine_sound {c : Nat.Partrec.Code} {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) {cap x y : ℕ}
    (h : runMachine (codeArr c) cap x = some y) :
    y = f x := by
  obtain ⟨cap₀, hcomp⟩ := runMachine_complete hc x
  have h1 := runMachine_mono (le_max_left cap cap₀) h
  have h2 := hcomp (max cap cap₀) (le_max_right cap cap₀)
  exact Option.some.inj (h1.symm.trans h2)

/-- Minimum cap at which `runMachine (codeArr c) cap x` succeeds. -/
noncomputable def minCodeCap (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) : ℕ :=
  Nat.find (show ∃ cap, (runMachine (codeArr c) cap x).isSome from by
    obtain ⟨cap₀, hcomp⟩ := runMachine_complete hc x
    exact ⟨cap₀, by rw [hcomp cap₀ le_rfl]; rfl⟩)

theorem minCodeCap_pos (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    1 ≤ minCodeCap c hc x := by
  have hspec := Nat.find_spec (show ∃ cap, (runMachine (codeArr c) cap x).isSome from by
    obtain ⟨cap₀, hcomp⟩ := runMachine_complete hc x
    exact ⟨cap₀, by rw [hcomp cap₀ le_rfl]; rfl⟩)
  change (runMachine (codeArr c) (minCodeCap c hc x) x).isSome = true at hspec
  unfold runMachine at hspec
  split_ifs at hspec with h1
  · exact h1.1
  · simp at hspec

theorem runMachine_eq_some_iff (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (cap x : ℕ) :
    runMachine (codeArr c) cap x = some (f x) ↔ minCodeCap c hc x ≤ cap := by
  constructor
  · intro h
    exact Nat.find_min' _ (by rw [h]; rfl)
  · intro hle
    have hspec := Nat.find_spec (show ∃ cap, (runMachine (codeArr c) cap x).isSome from by
      obtain ⟨cap₀, hcomp⟩ := runMachine_complete hc x
      exact ⟨cap₀, by rw [hcomp cap₀ le_rfl]; rfl⟩)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hspec
    have hyf : y = f x := runMachine_sound hc hy
    rw [hyf] at hy
    exact runMachine_mono hle hy

theorem runMachine_eq_none_iff (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (cap x : ℕ) :
    runMachine (codeArr c) cap x = none ↔ cap < minCodeCap c hc x := by
  cases h : runMachine (codeArr c) cap x with
  | none =>
    simp only [true_iff]
    by_contra hge
    have h1 := (runMachine_eq_some_iff c hc cap x).mpr (by wr_omega)
    rw [h] at h1; cases h1
  | some y =>
    have hyf : y = f x := runMachine_sound hc h
    subst hyf
    have hle := (runMachine_eq_some_iff c hc cap x).mp h
    simp only [reduceCtorEq, false_iff]
    wr_omega

/-- `minCodeCap c hc` is computable (by `Computable.nat_find` on primitive recursive `runMachine`). -/
theorem computable_minCodeCap (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) :
    Computable (minCodeCap c hc) := by
  -- Show `stepMachine (codeArr c)` is `Primrec₂`, hence `runMachine (codeArr c)` is `Primrec₂`.
  have hprog : Primrec (fun _ : (ℕ × MState) => codeArr c) := Primrec.const (codeArr c)
  have hgetD : ∀ (k : ℕ), Primrec (fun n : ℕ => (codeArr c).getD (3 * n + k) 0) := fun k =>
    (Primrec.list_getD 0).comp (Primrec.const (codeArr c))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const k))
  have hget0 : Primrec (fun n : ℕ => (codeArr c).getD (3 * n) 0) :=
    (hgetD 0).of_eq fun n => by simp
  have hget1 : Primrec (fun n : ℕ => (codeArr c).getD (3 * n + 1) 0) := hgetD 1
  have hget2 : Primrec (fun n : ℕ => (codeArr c).getD (3 * n + 2) 0) := hgetD 2
  have hunpair : Primrec Nat.unpair := Primrec.unpair
  have hpair : Primrec₂ Nat.pair := Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)
  have hstep : Primrec (fun p : ℕ × MState => stepMachine (codeArr c) p.1 p.2) := by
    let cap : ℕ × MState → ℕ := fun p => p.1
    let mode : ℕ × MState → ℕ := fun p => p.2.1
    let retVal : ℕ × MState → ℕ := fun p => p.2.2.1
    let stack : ℕ × MState → List MFrame := fun p => p.2.2.2
    have hcap : Primrec cap := Primrec.fst
    have hmode : Primrec mode := Primrec.fst.comp Primrec.snd
    have hret : Primrec retVal := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hstk : Primrec stack := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hlen : Primrec (fun p : ℕ × MState => (stack p).length) := Primrec.list_length.comp hstk
    -- Branch `mode = 0`: case split on `stack` via `Primrec.list_casesOn`.
    have hbr0 : Primrec (fun p : ℕ × MState =>
        match stack p with
        | [] => ((3, 0, []) : MState)
        | (node, _, arg, _, _) :: rest =>
          let tag := (codeArr c).getD (3 * node) 0
          let a1 := (codeArr c).getD (3 * node + 1) 0
          if tag = 0 then (1, 0, rest)
          else if tag = 1 then
            if arg < cap p then (1, arg + 1, rest) else (3, 0, stack p)
          else if tag = 2 then (1, (Nat.unpair arg).1, rest)
          else if tag = 3 then (1, (Nat.unpair arg).2, rest)
          else if tag = 4 then
            if (stack p).length < cap p then
              (0, retVal p, (a1, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest)
            else (3, 0, stack p)
          else if tag = 5 then
            let a2 := (codeArr c).getD (3 * node + 2) 0
            if (stack p).length < cap p then
              (0, retVal p, (a2, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest)
            else (3, 0, stack p)
          else if tag = 6 then
            let a := (Nat.unpair arg).1
            let n := (Nat.unpair arg).2
            if (stack p).length < cap p then
              (0, retVal p, (a1, 0, a, 0, 0) :: (node, 1, n, a, 0) :: rest)
            else (3, 0, stack p)
          else if tag = 7 then
            let a := (Nat.unpair arg).1
            let m := (Nat.unpair arg).2
            if (stack p).length < cap p then
              (0, retVal p, (a1, 0, arg, 0, 0) :: (node, 1, m, a, 0) :: rest)
            else (3, 0, stack p)
          else (3, 0, stack p)) := by
      let pOf : (ℕ × MState) × MFrame × List MFrame → ℕ × MState := Prod.fst
      let frOf : (ℕ × MState) × MFrame × List MFrame → MFrame := fun q => q.2.1
      let restOf : (ℕ × MState) × MFrame × List MFrame → List MFrame := fun q => q.2.2
      have hpOf : Primrec pOf := Primrec.fst
      have hrest : Primrec restOf := Primrec.snd.comp Primrec.snd
      have hnode : Primrec (fun q => (frOf q).1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
      have harg : Primrec (fun q => (frOf q).2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      have htag := hget0.comp hnode
      have ha1 := hget1.comp hnode
      have ha2 := hget2.comp hnode
      have hcap' := hcap.comp hpOf
      have hret' := hret.comp hpOf
      have hstk' := hstk.comp hpOf
      have hlen' := hlen.comp hpOf
      have hfail : Primrec (fun q => ((3, 0, stack (pOf q)) : MState)) :=
        Primrec.pair (Primrec.const 3) (Primrec.pair (Primrec.const 0) hstk')
      have hunpL := Primrec.fst.comp (hunpair.comp harg)
      have hunpR := Primrec.snd.comp (hunpair.comp harg)
      have hmkF : ∀ {f1 f2 f3 f4 f5 : (ℕ × MState) × MFrame × List MFrame → ℕ},
          Primrec f1 → Primrec f2 → Primrec f3 → Primrec f4 → Primrec f5 →
          Primrec (fun q => ((f1 q, f2 q, f3 q, f4 q, f5 q) : MFrame)) :=
        fun h1 h2 h3 h4 h5 => h1.pair (h2.pair (h3.pair (h4.pair h5)))
      have hltS := Primrec.nat_lt.comp hlen' hcap'
      have hbody0 : Primrec (fun q : (ℕ × MState) × MFrame × List MFrame =>
          let node := (frOf q).1
          let arg := (frOf q).2.2.1
          let rest := restOf q
          let tag := (codeArr c).getD (3 * node) 0
          let a1 := (codeArr c).getD (3 * node + 1) 0
          if tag = 0 then (1, 0, rest)
          else if tag = 1 then
            if arg < cap (pOf q) then (1, arg + 1, rest) else (3, 0, stack (pOf q))
          else if tag = 2 then (1, (Nat.unpair arg).1, rest)
          else if tag = 3 then (1, (Nat.unpair arg).2, rest)
          else if tag = 4 then
            if (stack (pOf q)).length < cap (pOf q) then
              (0, retVal (pOf q), (a1, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest)
            else (3, 0, stack (pOf q))
          else if tag = 5 then
            let a2 := (codeArr c).getD (3 * node + 2) 0
            if (stack (pOf q)).length < cap (pOf q) then
              (0, retVal (pOf q), (a2, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest)
            else (3, 0, stack (pOf q))
          else if tag = 6 then
            let a := (Nat.unpair arg).1
            let n := (Nat.unpair arg).2
            if (stack (pOf q)).length < cap (pOf q) then
              (0, retVal (pOf q), (a1, 0, a, 0, 0) :: (node, 1, n, a, 0) :: rest)
            else (3, 0, stack (pOf q))
          else if tag = 7 then
            let a := (Nat.unpair arg).1
            let m := (Nat.unpair arg).2
            if (stack (pOf q)).length < cap (pOf q) then
              (0, retVal (pOf q), (a1, 0, arg, 0, 0) :: (node, 1, m, a, 0) :: rest)
            else (3, 0, stack (pOf q))
          else (3, 0, stack (pOf q))) :=
        Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
          (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 0) hrest))
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
            (Primrec.ite (Primrec.nat_lt.comp harg hcap')
              (Primrec.pair (Primrec.const 1)
                (Primrec.pair (Primrec.nat_add.comp harg (Primrec.const 1)) hrest))
              hfail)
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
              (Primrec.pair (Primrec.const 1) (Primrec.pair hunpL hrest))
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
                (Primrec.pair (Primrec.const 1) (Primrec.pair hunpR hrest))
                (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
                  (Primrec.ite hltS
                    (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                      (Primrec.list_cons.comp
                        (hmkF ha1 (Primrec.const 0) harg (Primrec.const 0) (Primrec.const 0))
                        (Primrec.list_cons.comp
                          (hmkF hnode (Primrec.const 1) harg (Primrec.const 0) (Primrec.const 0)) hrest))))
                    hfail)
                  (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
                    (Primrec.ite hltS
                      (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                        (Primrec.list_cons.comp
                          (hmkF ha2 (Primrec.const 0) harg (Primrec.const 0) (Primrec.const 0))
                          (Primrec.list_cons.comp
                            (hmkF hnode (Primrec.const 1) harg (Primrec.const 0) (Primrec.const 0)) hrest))))
                      hfail)
                    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
                      (Primrec.ite hltS
                        (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                          (Primrec.list_cons.comp
                            (hmkF ha1 (Primrec.const 0) hunpL (Primrec.const 0) (Primrec.const 0))
                            (Primrec.list_cons.comp
                              (hmkF hnode (Primrec.const 1) hunpR hunpL (Primrec.const 0)) hrest))))
                        hfail)
                      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 7))
                        (Primrec.ite hltS
                          (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                            (Primrec.list_cons.comp
                              (hmkF ha1 (Primrec.const 0) harg (Primrec.const 0) (Primrec.const 0))
                              (Primrec.list_cons.comp
                                (hmkF hnode (Primrec.const 1) hunpR hunpL (Primrec.const 0)) hrest))))
                          hfail)
                        hfail)))))))
      exact (Primrec.list_casesOn hstk (Primrec.const (3, 0, [])) hbody0.to₂).of_eq fun p => by
        rcases p with ⟨c0, m0, r0, st0⟩
        cases st0 with
        | nil => rfl
        | cons fr rest => rcases fr with ⟨a1, a2, a3, a4, a5⟩; rfl
    have hbr1 : Primrec (fun p : ℕ × MState =>
        match stack p with
        | [] => ((2, retVal p, []) : MState)
        | (node, phase, arg, aux1, aux2) :: rest =>
          let tag := (codeArr c).getD (3 * node) 0
          let a1 := (codeArr c).getD (3 * node + 1) 0
          let a2 := (codeArr c).getD (3 * node + 2) 0
          if tag = 4 then
            if phase = 1 then
              if (stack p).length < cap p then
                (0, retVal p, (a2, 0, arg, 0, 0) :: (node, 2, arg, retVal p, 0) :: rest)
              else (3, 0, stack p)
            else
              if Nat.pair aux1 (retVal p) ≤ cap p then (1, Nat.pair aux1 (retVal p), rest)
              else (3, 0, stack p)
          else if tag = 5 then
            (0, retVal p, (a1, 0, retVal p, 0, 0) :: rest)
          else if tag = 6 then
            if aux2 = arg then (1, retVal p, rest)
            else
              let p1 := Nat.pair aux2 (retVal p)
              if p1 ≤ cap p then
                let p2 := Nat.pair aux1 p1
                if p2 ≤ cap p then
                  if (stack p).length < cap p then
                    (0, retVal p, (a2, 0, p2, 0, 0) :: (node, 1, arg, aux1, aux2 + 1) :: rest)
                  else (3, 0, stack p)
                else (3, 0, stack p)
              else (3, 0, stack p)
          else if tag = 7 then
            if retVal p = 0 then (1, arg, rest)
            else if arg < cap p then
              let m' := arg + 1
              let p' := Nat.pair aux1 m'
              if p' ≤ cap p then
                if (stack p).length < cap p then
                  (0, retVal p, (a1, 0, p', 0, 0) :: (node, 1, m', aux1, 0) :: rest)
                else (3, 0, stack p)
              else (3, 0, stack p)
            else (3, 0, stack p)
          else (3, 0, stack p)) := by
      let pOf : (ℕ × MState) × MFrame × List MFrame → ℕ × MState := Prod.fst
      let frOf : (ℕ × MState) × MFrame × List MFrame → MFrame := fun q => q.2.1
      let restOf : (ℕ × MState) × MFrame × List MFrame → List MFrame := fun q => q.2.2
      have hpOf : Primrec pOf := Primrec.fst
      have hrest : Primrec restOf := Primrec.snd.comp Primrec.snd
      have hnode : Primrec (fun q => (frOf q).1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
      have hphase : Primrec (fun q => (frOf q).2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      have harg : Primrec (fun q => (frOf q).2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      have haux1 : Primrec (fun q => (frOf q).2.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      have haux2 : Primrec (fun q => (frOf q).2.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      have htag := hget0.comp hnode
      have ha1 := hget1.comp hnode
      have ha2 := hget2.comp hnode
      have hcap' := hcap.comp hpOf
      have hret' := hret.comp hpOf
      have hstk' := hstk.comp hpOf
      have hlen' := hlen.comp hpOf
      have hfail : Primrec (fun q => ((3, 0, stack (pOf q)) : MState)) :=
        Primrec.pair (Primrec.const 3) (Primrec.pair (Primrec.const 0) hstk')
      have hmkF : ∀ {f1 f2 f3 f4 f5 : (ℕ × MState) × MFrame × List MFrame → ℕ},
          Primrec f1 → Primrec f2 → Primrec f3 → Primrec f4 → Primrec f5 →
          Primrec (fun q => ((f1 q, f2 q, f3 q, f4 q, f5 q) : MFrame)) :=
        fun h1 h2 h3 h4 h5 => h1.pair (h2.pair (h3.pair (h4.pair h5)))
      have hltS := Primrec.nat_lt.comp hlen' hcap'
      have hp_ar := hpair.comp haux1 hret'
      have hp1 := hpair.comp haux2 hret'
      have hp2 := hpair.comp haux1 hp1
      have hm' := Primrec.nat_add.comp harg (Primrec.const 1)
      have hpm := hpair.comp haux1 hm'
      have hbody1 : Primrec (fun q : (ℕ × MState) × MFrame × List MFrame =>
          let node := (frOf q).1
          let phase := (frOf q).2.1
          let arg := (frOf q).2.2.1
          let aux1 := (frOf q).2.2.2.1
          let aux2 := (frOf q).2.2.2.2
          let rest := restOf q
          let tag := (codeArr c).getD (3 * node) 0
          let a1 := (codeArr c).getD (3 * node + 1) 0
          let a2 := (codeArr c).getD (3 * node + 2) 0
          if tag = 4 then
            if phase = 1 then
              if (stack (pOf q)).length < cap (pOf q) then
                (0, retVal (pOf q), (a2, 0, arg, 0, 0) :: (node, 2, arg, retVal (pOf q), 0) :: rest)
              else (3, 0, stack (pOf q))
            else
              if Nat.pair aux1 (retVal (pOf q)) ≤ cap (pOf q) then (1, Nat.pair aux1 (retVal (pOf q)), rest)
              else (3, 0, stack (pOf q))
          else if tag = 5 then
            (0, retVal (pOf q), (a1, 0, retVal (pOf q), 0, 0) :: rest)
          else if tag = 6 then
            if aux2 = arg then (1, retVal (pOf q), rest)
            else
              let p1 := Nat.pair aux2 (retVal (pOf q))
              if p1 ≤ cap (pOf q) then
                let p2 := Nat.pair aux1 p1
                if p2 ≤ cap (pOf q) then
                  if (stack (pOf q)).length < cap (pOf q) then
                    (0, retVal (pOf q), (a2, 0, p2, 0, 0) :: (node, 1, arg, aux1, aux2 + 1) :: rest)
                  else (3, 0, stack (pOf q))
                else (3, 0, stack (pOf q))
              else (3, 0, stack (pOf q))
          else if tag = 7 then
            if retVal (pOf q) = 0 then (1, arg, rest)
            else if arg < cap (pOf q) then
              let m' := arg + 1
              let p' := Nat.pair aux1 m'
              if p' ≤ cap (pOf q) then
                if (stack (pOf q)).length < cap (pOf q) then
                  (0, retVal (pOf q), (a1, 0, p', 0, 0) :: (node, 1, m', aux1, 0) :: rest)
                else (3, 0, stack (pOf q))
              else (3, 0, stack (pOf q))
            else (3, 0, stack (pOf q))
          else (3, 0, stack (pOf q))) :=
        Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
          (Primrec.ite (Primrec.eq.comp hphase (Primrec.const 1))
            (Primrec.ite hltS
              (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                (Primrec.list_cons.comp
                  (hmkF ha2 (Primrec.const 0) harg (Primrec.const 0) (Primrec.const 0))
                  (Primrec.list_cons.comp
                    (hmkF hnode (Primrec.const 2) harg hret' (Primrec.const 0)) hrest))))
              hfail)
            (Primrec.ite (Primrec.nat_le.comp hp_ar hcap')
              (Primrec.pair (Primrec.const 1) (Primrec.pair hp_ar hrest))
              hfail))
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
            (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
              (Primrec.list_cons.comp
                (hmkF ha1 (Primrec.const 0) hret' (Primrec.const 0) (Primrec.const 0)) hrest)))
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
              (Primrec.ite (Primrec.eq.comp haux2 harg)
                (Primrec.pair (Primrec.const 1) (Primrec.pair hret' hrest))
                (Primrec.ite (Primrec.nat_le.comp hp1 hcap')
                  (Primrec.ite (Primrec.nat_le.comp hp2 hcap')
                    (Primrec.ite hltS
                      (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                        (Primrec.list_cons.comp
                          (hmkF ha2 (Primrec.const 0) hp2 (Primrec.const 0) (Primrec.const 0))
                          (Primrec.list_cons.comp
                            (hmkF hnode (Primrec.const 1) harg haux1
                              (Primrec.nat_add.comp haux2 (Primrec.const 1))) hrest))))
                      hfail)
                    hfail)
                  hfail))
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 7))
                (Primrec.ite (Primrec.eq.comp hret' (Primrec.const 0))
                  (Primrec.pair (Primrec.const 1) (Primrec.pair harg hrest))
                  (Primrec.ite (Primrec.nat_lt.comp harg hcap')
                    (Primrec.ite (Primrec.nat_le.comp hpm hcap')
                      (Primrec.ite hltS
                        (Primrec.pair (Primrec.const 0) (Primrec.pair hret'
                          (Primrec.list_cons.comp
                            (hmkF ha1 (Primrec.const 0) hpm (Primrec.const 0) (Primrec.const 0))
                            (Primrec.list_cons.comp
                              (hmkF hnode (Primrec.const 1) hm' haux1 (Primrec.const 0)) hrest))))
                        hfail)
                      hfail)
                    hfail))
                hfail)))
      exact (Primrec.list_casesOn hstk
        (Primrec.pair (Primrec.const 2) (Primrec.pair hret (Primrec.const []))) hbody1.to₂).of_eq fun p => by
        rcases p with ⟨c0, m0, r0, st0⟩
        cases st0 with
        | nil => rfl
        | cons fr rest => rcases fr with ⟨a1, a2, a3, a4, a5⟩; rfl
    exact Primrec.ite (Primrec.eq.comp hmode (Primrec.const 0)) hbr0
      (Primrec.ite (Primrec.eq.comp hmode (Primrec.const 1)) hbr1 Primrec.snd)
  have hinit : Primrec (fun x : ℕ => initMState x) :=
    Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0)
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0)
          (Primrec.pair Primrec.id (Primrec.pair (Primrec.const 0) (Primrec.const 0)))))
        (Primrec.const [])))
  have hiter : Primrec (fun p : ℕ × ℕ => (stepMachine (codeArr c) p.2)^[p.2] (initMState p.1)) :=
    Primrec.nat_iterate Primrec.snd (hinit.comp Primrec.fst)
      (hstep.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hpred : PrimrecPred (fun p : ℕ × ℕ => (runMachine (codeArr c) p.2 p.1).isSome = true) := by
    have heq : (fun p : ℕ × ℕ => (runMachine (codeArr c) p.2 p.1).isSome = true) =
        fun p => (1 ≤ p.2 ∧ p.1 ≤ p.2) ∧
          ((stepMachine (codeArr c) p.2)^[p.2] (initMState p.1)).1 = 2 := by
      funext ⟨x, cap⟩
      unfold runMachine
      by_cases h1 : 1 ≤ cap ∧ x ≤ cap
      · simp only [h1, ↓reduceIte, true_and]
        by_cases h2 : ((stepMachine (codeArr c) cap)^[cap] (initMState x)).1 = 2
        · simp [h2]
        · simp [h2]
      · simp [h1]
    rw [heq]
    exact ((Primrec.nat_le.comp (Primrec.const 1) Primrec.snd).and
      (Primrec.nat_le.comp Primrec.fst Primrec.snd)).and
      (Primrec.eq.comp (Primrec.fst.comp hiter) (Primrec.const 2))
  have hbool : Computable₂ (fun x cap => (runMachine (codeArr c) cap x).isSome) := by
    have hcomp := (PrimrecPred.decide hpred).to_comp
    exact hcomp.of_eq fun p => by simp
  have hr : Partrec (fun x => Nat.rfind (fun cap => Part.some ((runMachine (codeArr c) cap x).isSome))) :=
    Partrec.rfind hbool
  refine Partrec.of_eq hr fun x => ?_
  change (Nat.rfind fun cap => Part.some (runMachine (codeArr c) cap x).isSome) = Part.some (minCodeCap c hc x)
  rw [Part.eq_some_iff]
  refine (Nat.mem_rfind (p := fun cap => Part.some (runMachine (codeArr c) cap x).isSome)).mpr ⟨?_, ?_⟩
  · simp only [Part.mem_some_iff]
    have h := (runMachine_eq_some_iff c hc (minCodeCap c hc x) x).mpr le_rfl
    simp [h]
  · intro m hm
    simp only [Part.mem_some_iff, Bool.eq_false_iff, ne_eq]
    have h := (runMachine_eq_none_iff c hc m x).mpr hm
    simp [h]

/-! ## Section 3: Constant-list writer (`writeConstListProc`) -/

/-- Emit a fixed constant list `L` starting at `reg 0 + off`. -/
def writeConstListAux (off : ℕ) : List ℕ → Stmt
  | [] => .nop
  | v :: vs =>
      .seq (.store (.bin .add (.reg 0) (.const off)) (.const v))
        (writeConstListAux (off + 1) vs)

/-- Procedure writing constant list `L` at `dst = arg 0` and returning `L.length`. -/
def writeConstListProc (L : List ℕ) : Stmt :=
  .seq (writeConstListAux 0 L) (.ret (.const L.length))

theorem writeConstListAux_noRand (off : ℕ) : ∀ L : List ℕ, (writeConstListAux off L).NoRand
  | [] => trivial
  | _ :: vs => ⟨trivial, writeConstListAux_noRand (off + 1) vs⟩

theorem writeConstListProc_noRand (L : List ℕ) : (writeConstListProc L).NoRand :=
  ⟨writeConstListAux_noRand 0 L, trivial⟩

def writeConstListSpec (w : ℕ) (L : List ℕ) : Spec ℕ where
  pre := fun dst args =>
    ⌜args = [dst] ∧ dst + L.length < 2 ^ w ∧ (∀ v ∈ L, v < 2 ^ w) ∧ L.length < 2 ^ w⌝ *
    Assn.free dst L.length * $ ((7 * L.length + 10 : ℕ) : ℤ)
  post := fun dst args v =>
    ⌜args = [dst] ∧ v = L.length⌝ * Assn.list dst L

private lemma pure_mul_of_true {φ : Prop} {P : Assn} (h : φ) : ⌜φ⌝ * P = P := by
  rw [eq_true h, Assn.pure_true, one_mul]

private lemma writeConstListAux_tri {w : ℕ} {prog : Program} (dst : ℕ) :
    ∀ (off : ℕ) (L : List ℕ) (c : ℤ),
      dst + off + L.length < 2 ^ w →
      (∀ v ∈ L, v < 2 ^ w) →
      (7 * L.length + 1 : ℤ) ≤ c →
      Tri w prog
        (fun ρ => ⌜ρ = argRegs [dst]⌝ * $ c * Assn.free (dst + off) L.length)
        (writeConstListAux off L)
        (fun o ρ => ⌜o = .normal ∧ ρ = argRegs [dst]⌝ *
          $ (c - (7 * L.length + 1)) * Assn.list (dst + off) L) := by
  intro off L
  induction L generalizing off with
  | nil =>
    intro c _ _ hc
    have hnop := Tri.nop (w := w) (p := prog) (ρ := argRegs [dst]) (c := c) (H := Assn.free (dst + off) 0)
    refine hnop.conseq (fun ρ => Assn.le_mul_gc _) fun o ρ => ?_
    simp only [List.length_nil, Assn.free, Assn.list, List.replicate_zero]
    exact Assn.le_mul_gc _
  | cons v vs ih =>
    intro c hfit hvs hc
    have hdst_lt : dst < 2 ^ w := by wr_omega
    have hoff_lt : off < 2 ^ w := by wr_omega
    have haddr_lt : dst + off < 2 ^ w := by wr_omega
    have hv_lt : v < 2 ^ w := hvs v List.mem_cons_self
    have hfree_split : Assn.free (dst + off) (v :: vs).length =
        ((dst + off) ↦ 0) * Assn.free (dst + (off + 1)) vs.length := by
      rw [List.length_cons, show vs.length + 1 = 1 + vs.length by wr_omega, Assn.free_add]
      simp only [Assn.free, List.replicate_one, Assn.list, mul_one, show dst + off + 1 = dst + (off + 1) by wr_omega]
    have ha : EvalsTo w (argRegs [dst]) (((dst + off) ↦ 0) * Assn.free (dst + (off + 1)) vs.length)
        (.bin .add (.reg 0) (.const off)) (dst + off) := by
      refine EvalsTo.bin (EvalsTo.reg 0) (EvalsTo.const hoff_lt) ?_
      simp [BinOp.eval, haddr_lt]
    have he : EvalsTo w (argRegs [dst]) (((dst + off) ↦ 0) * Assn.free (dst + (off + 1)) vs.length)
        (.const v) v := EvalsTo.const hv_lt
    have hst := Tri.store (w := w) (p := prog) (c := c - 1) ha he
    have hih := ih (off + 1) (c - 1 - 5) (by simp at hfit; wr_omega)
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) (by simp at hc; wr_omega)
    have hih_f := hih.frame ((dst + off) ↦ v)
    have hseq := Tri.seq_normal
      (h₁ := hst.mono_post fun o ρ => by
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
        have hsz : ((Expr.bin .add (.reg 0) (.const off)).size + (Expr.const v).size + 1 : ℤ) = 5 := by
          simp [Expr.size]
        rw [hsz, pure_mul_of_true ho, mul_assoc, pure_mul_of_true hρ]
        exact (by ac_rfl : $ (c - 1 - 5) * (((dst + off) ↦ v) * Assn.free (dst + (off + 1)) vs.length) =
          $ (c - 1 - 5) * (Assn.free (dst + (off + 1)) vs.length * ((dst + off) ↦ v))).le)
      (h₂ := hih_f)
    refine hseq.conseq (fun ρ => ?_) (fun o ρ => ?_)
    · rw [hfree_split, Assn.credits_sub c 1]
      exact (by ac_rfl : ⌜ρ = argRegs [dst]⌝ * ($ 1 * $ (c - 1)) *
          (((dst + off) ↦ 0) * Assn.free (dst + (off + 1)) vs.length) =
          $ 1 * (⌜ρ = argRegs [dst]⌝ * $ (c - 1) *
            (((dst + off) ↦ 0) * Assn.free (dst + (off + 1)) vs.length))).le.trans
        (Assn.le_mul_gc _)
    · rw [mul_assoc, mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      have hcred : (c - 1 - 5 - (7 * vs.length + 1) : ℤ) =
          (c - (7 * (v :: vs).length + 1) : ℤ) + 1 := by
        simp only [List.length_cons]; push_cast; wr_omega
      rw [hcred, Assn.credits_add, mul_assoc, mul_assoc, pure_mul_of_true ⟨ho, hρ⟩]
      have hlist : ((dst + off) ↦ v) * Assn.list (dst + (off + 1)) vs = Assn.list (dst + off) (v :: vs) := by
        rw [Assn.list_cons, show dst + off + 1 = dst + (off + 1) by wr_omega]
      calc $ (c - (7 * (v :: vs).length + 1)) *
              ($ 1 * (Assn.list (dst + (off + 1)) vs * ((dst + off) ↦ v)))
          = ($ (c - (7 * (v :: vs).length + 1)) * Assn.list (dst + off) (v :: vs)) * $ 1 := by
              rw [mul_comm (Assn.list (dst + (off + 1)) vs) ((dst + off) ↦ v), hlist]; ac_rfl
        _ ≤ ($ (c - (7 * (v :: vs).length + 1)) * Assn.list (dst + off) (v :: vs)) * Assn.gc :=
              Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
        _ = $ (c - (7 * (v :: vs).length + 1)) * (Assn.list (dst + off) (v :: vs) * Assn.gc) := by
              rw [mul_assoc]

theorem writeConstListProc_meets {w : ℕ} {prog : Program} {f : ℕ} (L : List ℕ)
    (hp : prog.procs[f]? = some (writeConstListProc L)) :
    Meets w prog f (writeConstListSpec w L) := by
  refine ⟨writeConstListProc L, hp, fun dst args => ?_⟩
  dsimp only [writeConstListSpec]
  refine Tri.conseq (P := fun ρ => ⌜args = [dst] ∧ dst + L.length < 2 ^ w ∧
      (∀ v ∈ L, v < 2 ^ w) ∧ L.length < 2 ^ w⌝ *
      (⌜ρ = argRegs [dst]⌝ * $ ((7 * L.length + 10 : ℕ) : ℤ) * Assn.free dst L.length))
    (Q := fun o _ => ⌜args = [dst] ∧ o.value = L.length⌝ * Assn.list dst L) ?_
    (fun ρ => by
      refine Assn.pure_mul_le.mpr fun hρ => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, hfit, hvs, hlen⟩ => ?_
      rw [pure_mul_of_true ⟨hargs, hfit, hvs, hlen⟩, mul_assoc, pure_mul_of_true (hargs ▸ hρ)]
      rw [← mul_assoc]
      exact (by ac_rfl : Assn.free dst L.length * $ ((7 * L.length + 10 : ℕ) : ℤ) =
        $ ((7 * L.length + 10 : ℕ) : ℤ) * Assn.free dst L.length).le.trans (Assn.le_mul_gc _))
    (fun o _ => Assn.le_mul_gc _)
  refine Tri.pure_pre fun ⟨hargs, hfit, hvs, hlen⟩ => ?_
  have h1 := writeConstListAux_tri (w := w) (prog := prog) dst 0 L ((7 * L.length + 9 : ℕ) : ℤ)
    (by wr_omega) hvs (by wr_omega)
  have hret := Tri.ret (w := w) (p := prog) (ρ := argRegs [dst])
    (c := ((7 * L.length + 9 : ℕ) : ℤ) - (7 * L.length + 1))
    (H := Assn.list dst L) (EvalsTo.const hlen)
  have hseq := Tri.seq_normal
    (h₁ := h1.mono_post fun o ρ => by
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      refine Assn.le_pure_mul ho ?_
      rw [Nat.add_zero, mul_assoc]
      exact Assn.le_pure_mul hρ le_rfl)
    (h₂ := hret)
  refine hseq.conseq (fun ρ => ?_) (fun o ρ => ?_)
  · rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hρ => ?_
    have hcred : $ ((7 * L.length + 10 : ℕ) : ℤ) = $ 1 * $ ((7 * L.length + 9 : ℕ) : ℤ) := by
      rw [Assn.credits_mul_credits]; congr 1; wr_omega
    rw [hcred, mul_assoc, pure_mul_of_true hρ, Nat.add_zero]
    rw [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_mul_gc _)
  · rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
    have hval : o.value = L.length := by rw [ho]; rfl
    have hsz : (((7 * L.length + 9 : ℕ) : ℤ) - (7 * L.length + 1) - ((Expr.const L.length).size + 1)) = 6 := by
      simp [Expr.size]
    rw [hsz, pure_mul_of_true ⟨hargs, hval⟩]
    exact (mul_comm _ _).le.trans
      (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega)))

/-! ## Section 4: Word-RAM stack-machine representation and `evalCodeCapped` -/

/-- Flatten a list of frames (top of stack at the END of the array!) into `5 * cap` words:
frame `stack[stack.length - 1 - i]` sits at offset `5 * i .. 5 * i + 4` (`i < stack.length`),
so push writes at `5 * sp` and pop decrements `sp`! -/
def flattenFrames (stack : List MFrame) : List ℕ :=
  stack.reverse.flatMap fun fr => [fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2]

theorem flattenFrames_length (stack : List MFrame) :
    (flattenFrames stack).length = 5 * stack.length := by
  induction stack with
  | nil => simp [flattenFrames]
  | cons fr rest ih =>
    simp only [flattenFrames, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    wr_omega

theorem flattenFrames_cons (fr : MFrame) (rest : List MFrame) :
    flattenFrames (fr :: rest) =
      flattenFrames rest ++ [fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2] := by
  simp [flattenFrames]

/-- Heap representation of machine state `st = (mode, retVal, stack)` inside a buffer of
`3 + 5 * cap` words at `buf`:
- `buf + 0`: `mode`,
- `buf + 1`: `retVal`,
- `buf + 2`: `stack.length`,
- `buf + 3 .. buf + 3 + 5 * stack.length - 1`: `flattenFrames stack`,
- `buf + 3 + 5 * stack.length .. buf + 3 + 5 * cap - 1`: unused `Assn.block`. -/
def mStateAssn (buf cap : ℕ) (st : MState) : Assn :=
  ⌜st.2.2.length ≤ cap⌝ *
  Assn.list buf [st.1, st.2.1, st.2.2.length] *
  Assn.list (buf + 3) (flattenFrames st.2.2) *
  Assn.block (buf + 3 + 5 * st.2.2.length) (5 * (cap - st.2.2.length))

theorem mStateAssn_le_block (buf cap : ℕ) (st : MState) :
    mStateAssn buf cap st ≤ Assn.block buf (3 + 5 * cap) := by
  unfold mStateAssn
  rw [mul_assoc, mul_assoc]
  refine Assn.pure_mul_le.mpr fun hle => ?_
  have h1 : Assn.list buf [st.1, st.2.1, st.2.2.length] ≤ Assn.block buf 3 :=
    Assn.list_le_block rfl
  have h2 : Assn.list (buf + 3) (flattenFrames st.2.2) ≤ Assn.block (buf + 3) (5 * st.2.2.length) :=
    Assn.list_le_block (flattenFrames_length st.2.2)
  calc
    Assn.list buf [st.1, st.2.1, st.2.2.length] * (Assn.list (buf + 3) (flattenFrames st.2.2) *
        Assn.block (buf + 3 + 5 * st.2.2.length) (5 * (cap - st.2.2.length)))
      ≤ Assn.block buf 3 * (Assn.block (buf + 3) (5 * st.2.2.length) *
        Assn.block (buf + 3 + 5 * st.2.2.length) (5 * (cap - st.2.2.length))) :=
      Assn.mul_le_mul_of_le h1 (Assn.mul_le_mul_of_le h2 le_rfl)
    _ = Assn.block buf (3 + 5 * st.2.2.length) *
        Assn.block (buf + (3 + 5 * st.2.2.length)) (5 * (cap - st.2.2.length)) := by
      rw [← mul_assoc, ← Assn.block_add, Nat.add_assoc]
    _ = Assn.block buf (3 + 5 * cap) := by
      rw [← Assn.block_add, show 3 + 5 * st.2.2.length + 5 * (cap - st.2.2.length) = 3 + 5 * cap by wr_omega]

/-- Boundedness invariant on all values stored inside `st`. -/
def MStateBounded (nNodes cap : ℕ) (st : MState) : Prop :=
  st.1 ≤ 3 ∧ st.2.1 ≤ cap ∧ st.2.2.length ≤ cap ∧
  ∀ fr ∈ st.2.2, fr.1 < nNodes ∧ fr.2.1 ≤ 2 ∧ fr.2.2.1 ≤ cap ∧ fr.2.2.2.1 ≤ cap ∧ fr.2.2.2.2 ≤ cap

private lemma mStateBounded_mk {nNodes cap mode retVal : ℕ} {stack : List MFrame}
    (h1 : mode ≤ 3) (h2 : retVal ≤ cap) (h3 : stack.length ≤ cap)
    (h4 : ∀ fr ∈ stack, fr.1 < nNodes ∧ fr.2.1 ≤ 2 ∧ fr.2.2.1 ≤ cap ∧ fr.2.2.2.1 ≤ cap ∧ fr.2.2.2.2 ≤ cap) :
    MStateBounded nNodes cap (mode, retVal, stack) := ⟨h1, h2, h3, h4⟩

theorem stepMachine_bounded {prog : List ℕ} {cap : ℕ} (hV : CodeProgValid prog) {st : MState}
    (hb : MStateBounded (prog.length / 3) cap st) :
    MStateBounded (prog.length / 3) cap (stepMachine prog cap st) := by
  rcases st with ⟨mode, retVal, stack⟩
  rcases hb with ⟨hm, hr, hlen, hfrs⟩
  dsimp only at hm hr hlen hfrs
  unfold stepMachine
  dsimp only
  by_cases hm0 : mode = 0
  · simp only [hm0, ↓reduceIte]
    cases stack with
    | nil => exact mStateBounded_mk (by wr_omega) (by wr_omega) (by simp) (fun _ h => by simp at h)
    | cons fr rest =>
      rcases fr with ⟨node, phase, arg, aux1, aux2⟩
      have hfr := hfrs _ List.mem_cons_self
      dsimp only at hfr
      have hrest : ∀ f ∈ rest, f.1 < prog.length / 3 ∧ f.2.1 ≤ 2 ∧ f.2.2.1 ≤ cap ∧ f.2.2.2.1 ≤ cap ∧ f.2.2.2.2 ≤ cap :=
        fun f hf => hfrs f (List.mem_cons_of_mem _ hf)
      have hnd := hV.2.2 node hfr.1
      dsimp only
      wr_set tag := prog.getD (3 * node) 0
      wr_set a1 := prog.getD (3 * node + 1) 0
      wr_set a2 := prog.getD (3 * node + 2) 0
      have hfail : MStateBounded (prog.length / 3) cap (3, 0, (node, phase, arg, aux1, aux2) :: rest) :=
        mStateBounded_mk (by wr_omega) (by wr_omega) hlen hfrs
      by_cases h0 : tag = 0
      · rw [if_pos h0]; exact mStateBounded_mk (by wr_omega) (by wr_omega) (by simp at hlen; wr_omega) hrest
      rw [if_neg h0]
      by_cases h1 : tag = 1
      · rw [if_pos h1]; by_cases hc : arg < cap
        · rw [if_pos hc]; exact mStateBounded_mk (by wr_omega) (by wr_omega) (by simp at hlen; wr_omega) hrest
        · rw [if_neg hc]; exact hfail
      rw [if_neg h1]
      by_cases h2 : tag = 2
      · rw [if_pos h2]
        exact mStateBounded_mk (by wr_omega) ((Nat.unpair_left_le arg).trans hfr.2.2.1) (by simp at hlen; wr_omega) hrest
      rw [if_neg h2]
      by_cases h3 : tag = 3
      · rw [if_pos h3]
        exact mStateBounded_mk (by wr_omega) ((Nat.unpair_right_le arg).trans hfr.2.2.1) (by simp at hlen; wr_omega) hrest
      rw [if_neg h3]
      by_cases h4 : tag = 4
      · rw [if_pos h4]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
        · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · dsimp only; exact ⟨hnd.2.1, by wr_omega, hfr.2.2.1, by wr_omega, by wr_omega⟩
          · dsimp only; exact ⟨hfr.1, by wr_omega, hfr.2.2.1, by wr_omega, by wr_omega⟩
          · exact hrest f hf
        · rw [if_neg hc]; exact hfail
      rw [if_neg h4]
      by_cases h5 : tag = 5
      · rw [if_pos h5]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
        · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · dsimp only; exact ⟨hnd.2.2, by wr_omega, hfr.2.2.1, by wr_omega, by wr_omega⟩
          · dsimp only; exact ⟨hfr.1, by wr_omega, hfr.2.2.1, by wr_omega, by wr_omega⟩
          · exact hrest f hf
        · rw [if_neg hc]; exact hfail
      rw [if_neg h5]
      by_cases h6 : tag = 6
      · rw [if_pos h6]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
        · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · dsimp only; exact ⟨hnd.2.1, by wr_omega, (Nat.unpair_left_le arg).trans hfr.2.2.1, by wr_omega, by wr_omega⟩
          · dsimp only; exact ⟨hfr.1, by wr_omega, (Nat.unpair_right_le arg).trans hfr.2.2.1,
              (Nat.unpair_left_le arg).trans hfr.2.2.1, by wr_omega⟩
          · exact hrest f hf
        · rw [if_neg hc]; exact hfail
      rw [if_neg h6]
      by_cases h7 : tag = 7
      · rw [if_pos h7]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
        · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · dsimp only; exact ⟨hnd.2.1, by wr_omega, hfr.2.2.1, by wr_omega, by wr_omega⟩
          · dsimp only; exact ⟨hfr.1, by wr_omega, (Nat.unpair_right_le arg).trans hfr.2.2.1,
              (Nat.unpair_left_le arg).trans hfr.2.2.1, by wr_omega⟩
          · exact hrest f hf
        · rw [if_neg hc]; exact hfail
      · rw [if_neg h7]; exact hfail
  · rw [if_neg hm0]
    by_cases hm1 : mode = 1
    · rw [if_pos hm1]
      cases stack with
      | nil => exact mStateBounded_mk (by wr_omega) hr (by simp) (fun _ h => by simp at h)
      | cons fr rest =>
        rcases fr with ⟨node, phase, arg, aux1, aux2⟩
        have hfr := hfrs _ List.mem_cons_self
        dsimp only at hfr
        have hrest : ∀ f ∈ rest, f.1 < prog.length / 3 ∧ f.2.1 ≤ 2 ∧ f.2.2.1 ≤ cap ∧ f.2.2.2.1 ≤ cap ∧ f.2.2.2.2 ≤ cap :=
          fun f hf => hfrs f (List.mem_cons_of_mem _ hf)
        have hnd := hV.2.2 node hfr.1
        dsimp only
        wr_set tag := prog.getD (3 * node) 0
        wr_set a1 := prog.getD (3 * node + 1) 0
        wr_set a2 := prog.getD (3 * node + 2) 0
        have hfail : MStateBounded (prog.length / 3) cap (3, 0, (node, phase, arg, aux1, aux2) :: rest) :=
          mStateBounded_mk (by wr_omega) (by wr_omega) hlen hfrs
        by_cases h4 : tag = 4
        · rw [if_pos h4]; by_cases hp : phase = 1
          · rw [if_pos hp]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
            · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
              simp only [List.mem_cons] at hf
              rcases hf with rfl | rfl | hf
              · dsimp only; exact ⟨hnd.2.2, by wr_omega, hfr.2.2.1, by wr_omega, by wr_omega⟩
              · dsimp only; exact ⟨hfr.1, by wr_omega, hfr.2.2.1, hr, by wr_omega⟩
              · exact hrest f hf
            · rw [if_neg hc]; exact hfail
          · rw [if_neg hp]; by_cases hpr : Nat.pair aux1 retVal ≤ cap
            · rw [if_pos hpr]; exact mStateBounded_mk (by wr_omega) hpr (by simp at hlen; wr_omega) hrest
            · rw [if_neg hpr]; exact hfail
        rw [if_neg h4]
        by_cases h5 : tag = 5
        · rw [if_pos h5]
          refine mStateBounded_mk (by wr_omega) hr (by simp at hlen ⊢; exact hlen) fun f hf => ?_
          simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · dsimp only; exact ⟨hnd.2.1, by wr_omega, hr, by wr_omega, by wr_omega⟩
          · exact hrest f hf
        rw [if_neg h5]
        by_cases h6 : tag = 6
        · rw [if_pos h6]; by_cases he : aux2 = arg
          · rw [if_pos he]; exact mStateBounded_mk (by wr_omega) hr (by simp at hlen; wr_omega) hrest
          · rw [if_neg he]; by_cases hp1 : Nat.pair aux2 retVal ≤ cap
            · rw [if_pos hp1]; by_cases hp2 : Nat.pair aux1 (Nat.pair aux2 retVal) ≤ cap
              · rw [if_pos hp2]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
                · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
                  simp only [List.mem_cons] at hf
                  rcases hf with rfl | rfl | hf
                  · dsimp only; exact ⟨hnd.2.2, by wr_omega, hp2, by wr_omega, by wr_omega⟩
                  · dsimp only; exact ⟨hfr.1, by wr_omega, hfr.2.2.1, hfr.2.2.2.1, by
                      have h2 : aux2 * aux2 + aux2 ≤ Nat.pair aux2 retVal ∨ aux2 < retVal := by
                        unfold Nat.pair; split_ifs with hlt <;> [right; left] <;> wr_omega
                      rcases h2 with h2 | h2
                      · have : 1 ≤ cap := by simp at hc; wr_omega
                        have : aux2 < cap := by wr_nlinarith
                        wr_omega
                      · wr_omega⟩
                  · exact hrest f hf
                · rw [if_neg hc]; exact hfail
              · rw [if_neg hp2]; exact hfail
            · rw [if_neg hp1]; exact hfail
        rw [if_neg h6]
        by_cases h7 : tag = 7
        · rw [if_pos h7]; by_cases hz : retVal = 0
          · rw [if_pos hz]; exact mStateBounded_mk (by wr_omega) hfr.2.2.1 (by simp at hlen; wr_omega) hrest
          · rw [if_neg hz]; by_cases ha : arg < cap
            · rw [if_pos ha]; by_cases hp : Nat.pair aux1 (arg + 1) ≤ cap
              · rw [if_pos hp]; by_cases hc : ((node, phase, arg, aux1, aux2) :: rest).length < cap
                · rw [if_pos hc]; refine mStateBounded_mk (by wr_omega) hr (by simp at hc ⊢; wr_omega) fun f hf => ?_
                  simp only [List.mem_cons] at hf
                  rcases hf with rfl | rfl | hf
                  · dsimp only; exact ⟨hnd.2.1, by wr_omega, hp, by wr_omega, by wr_omega⟩
                  · dsimp only; exact ⟨hfr.1, by wr_omega, by wr_omega, hfr.2.2.2.1, by wr_omega⟩
                  · exact hrest f hf
                · rw [if_neg hc]; exact hfail
              · rw [if_neg hp]; exact hfail
            · rw [if_neg ha]; exact hfail
        · rw [if_neg h7]; exact hfail
    · rw [if_neg hm1]; exact mStateBounded_mk hm hr hlen hfrs

/-- Execute one step of the bytecode stack machine in `mode = 0`. -/
wram_def evalStepMode0 (unpairP : ℕ) (progPtr, cap, buf) {
  sp := mem[buf + 2]
  if sp == 0 {
    mem[buf] := 3
    mem[buf + 1] := 0
    return 3
  } else {
    top := buf + 3 + 5 * (sp - 1)
    node := mem[top]
    arg := mem[top + 2]
    tag := mem[progPtr + 3 * node]
    a1 := mem[progPtr + 3 * node + 1]
    if tag == 0 {
      mem[buf] := 1
      mem[buf + 1] := 0
      mem[buf + 2] := sp - 1
      return 1
    } else {
      if tag == 1 {
        if arg < cap {
          mem[buf] := 1
          mem[buf + 1] := arg + 1
          mem[buf + 2] := sp - 1
          return 1
        } else {
          mem[buf] := 3
          mem[buf + 1] := 0
          return 3
        }
      } else {
        if tag == 2 {
          v := unpairP(arg, 0)
          mem[buf] := 1
          mem[buf + 1] := v
          mem[buf + 2] := sp - 1
          return 1
        } else {
          if tag == 3 {
            v := unpairP(arg, 1)
            mem[buf] := 1
            mem[buf + 1] := v
            mem[buf + 2] := sp - 1
            return 1
          } else {
            if tag == 4 {
              if sp < cap {
                mem[top + 1] := 1
                mem[top + 3] := 0
                mem[top + 4] := 0
                nxt := top + 5
                mem[nxt] := a1
                mem[nxt + 1] := 0
                mem[nxt + 2] := arg
                mem[nxt + 3] := 0
                mem[nxt + 4] := 0
                mem[buf + 2] := sp + 1
                return 0
              } else {
                mem[buf] := 3
                mem[buf + 1] := 0
                return 3
              }
            } else {
              if tag == 5 {
                a2 := mem[progPtr + 3 * node + 2]
                if sp < cap {
                  mem[top + 1] := 1
                  mem[top + 3] := 0
                  mem[top + 4] := 0
                  nxt := top + 5
                  mem[nxt] := a2
                  mem[nxt + 1] := 0
                  mem[nxt + 2] := arg
                  mem[nxt + 3] := 0
                  mem[nxt + 4] := 0
                  mem[buf + 2] := sp + 1
                  return 0
                } else {
                  mem[buf] := 3
                  mem[buf + 1] := 0
                  return 3
                }
              } else {
                if tag == 6 {
                  a := unpairP(arg, 0)
                  n := unpairP(arg, 1)
                  if sp < cap {
                    mem[top + 1] := 1
                    mem[top + 2] := n
                    mem[top + 3] := a
                    mem[top + 4] := 0
                    nxt := top + 5
                    mem[nxt] := a1
                    mem[nxt + 1] := 0
                    mem[nxt + 2] := a
                    mem[nxt + 3] := 0
                    mem[nxt + 4] := 0
                    mem[buf + 2] := sp + 1
                    return 0
                  } else {
                    mem[buf] := 3
                    mem[buf + 1] := 0
                    return 3
                  }
                } else {
                  if tag == 7 {
                    a := unpairP(arg, 0)
                    m := unpairP(arg, 1)
                    if sp < cap {
                      mem[top + 1] := 1
                      mem[top + 2] := m
                      mem[top + 3] := a
                      mem[top + 4] := 0
                      nxt := top + 5
                      mem[nxt] := a1
                      mem[nxt + 1] := 0
                      mem[nxt + 2] := arg
                      mem[nxt + 3] := 0
                      mem[nxt + 4] := 0
                      mem[buf + 2] := sp + 1
                      return 0
                    } else {
                      mem[buf] := 3
                      mem[buf + 1] := 0
                      return 3
                    }
                  } else {
                    mem[buf] := 3
                    mem[buf + 1] := 0
                    return 3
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

/-- Execute one step of the bytecode stack machine in `mode = 1`. -/
wram_def evalStepMode1 (pairCapP : ℕ) (progPtr, cap, buf) {
  retVal := mem[buf + 1]
  sp := mem[buf + 2]
  if sp == 0 {
    mem[buf] := 2
    return 2
  } else {
    top := buf + 3 + 5 * (sp - 1)
    node := mem[top]
    phase := mem[top + 1]
    arg := mem[top + 2]
    aux1 := mem[top + 3]
    aux2 := mem[top + 4]
    tag := mem[progPtr + 3 * node]
    a1 := mem[progPtr + 3 * node + 1]
    a2 := mem[progPtr + 3 * node + 2]
    if tag == 4 {
      if phase == 1 {
        if sp < cap {
          mem[top + 1] := 2
          mem[top + 3] := retVal
          mem[top + 4] := 0
          nxt := top + 5
          mem[nxt] := a2
          mem[nxt + 1] := 0
          mem[nxt + 2] := arg
          mem[nxt + 3] := 0
          mem[nxt + 4] := 0
          mem[buf] := 0
          mem[buf + 2] := sp + 1
          return 0
        } else {
          mem[buf] := 3
          mem[buf + 1] := 0
          return 3
        }
      } else {
        pr := pairCapP(aux1, retVal, cap)
        if pr {
          mem[buf] := 1
          mem[buf + 1] := pr - 1
          mem[buf + 2] := sp - 1
          return 1
        } else {
          mem[buf] := 3
          mem[buf + 1] := 0
          return 3
        }
      }
    } else {
      if tag == 5 {
        mem[top] := a1
        mem[top + 1] := 0
        mem[top + 2] := retVal
        mem[top + 3] := 0
        mem[top + 4] := 0
        mem[buf] := 0
        return 0
      } else {
        if tag == 6 {
          if aux2 == arg {
            mem[buf] := 1
            mem[buf + 2] := sp - 1
            return 1
          } else {
            p1 := pairCapP(aux2, retVal, cap)
            if p1 {
              p2 := pairCapP(aux1, p1 - 1, cap)
              if p2 {
                if sp < cap {
                  mem[top + 1] := 1
                  mem[top + 4] := aux2 + 1
                  nxt := top + 5
                  mem[nxt] := a2
                  mem[nxt + 1] := 0
                  mem[nxt + 2] := p2 - 1
                  mem[nxt + 3] := 0
                  mem[nxt + 4] := 0
                  mem[buf] := 0
                  mem[buf + 2] := sp + 1
                  return 0
                } else {
                  mem[buf] := 3
                  mem[buf + 1] := 0
                  return 3
                }
              } else {
                mem[buf] := 3
                mem[buf + 1] := 0
                return 3
              }
            } else {
              mem[buf] := 3
              mem[buf + 1] := 0
              return 3
            }
          }
        } else {
          if tag == 7 {
            if retVal == 0 {
              mem[buf] := 1
              mem[buf + 1] := arg
              mem[buf + 2] := sp - 1
              return 1
            } else {
              if arg < cap {
                m2 := arg + 1
                pr := pairCapP(aux1, m2, cap)
                if pr {
                  if sp < cap {
                    mem[top + 1] := 1
                    mem[top + 2] := m2
                    mem[top + 4] := 0
                    nxt := top + 5
                    mem[nxt] := a1
                    mem[nxt + 1] := 0
                    mem[nxt + 2] := pr - 1
                    mem[nxt + 3] := 0
                    mem[nxt + 4] := 0
                    mem[buf] := 0
                    mem[buf + 2] := sp + 1
                    return 0
                  } else {
                    mem[buf] := 3
                    mem[buf + 1] := 0
                    return 3
                  }
                } else {
                  mem[buf] := 3
                  mem[buf + 1] := 0
                  return 3
                }
              } else {
                mem[buf] := 3
                mem[buf + 1] := 0
                return 3
              }
            }
          } else {
            mem[buf] := 3
            mem[buf + 1] := 0
            return 3
          }
        }
      }
    }
  }
}

/-- Dispatch one step of `stepMachine`. -/
wram_def evalCodeStep (step0P step1P : ℕ) (progPtr, cap, buf) {
  mode := mem[buf]
  if mode == 0 {
    r := step0P(progPtr, cap, buf)
    return r
  } else {
    if mode == 1 {
      r := step1P(progPtr, cap, buf)
      return r
    } else {
      return mode
    }
  }
}

/-- Cost upper bound per step of `evalCodeStep`. -/
def evalStepCost (cap : ℕ) : ℕ :=
  110 * (Nat.size cap + 1) + 320

/-- Specification of `evalStepMode0`, `evalStepMode1`, and `evalCodeStep`. -/
def evalStepModeSpec (w : ℕ) (reqMode : Option ℕ) : Spec (List ℕ × ℕ × MState) where
  pre := fun (prog, cap, st) args => ⨆ (progPtr : ℕ) (buf : ℕ),
    ⌜args = [progPtr, cap, buf] ∧
      CodeProgValid prog ∧
      MStateBounded (prog.length / 3) cap st ∧
      (∀ m, reqMode = some m → st.1 = m) ∧
      progPtr + prog.length < 2 ^ w ∧
      buf + 3 + 5 * cap < 2 ^ w ∧
      cap + 1 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list progPtr prog * mStateAssn buf cap st * $ (evalStepCost cap : ℤ)
  post := fun (prog, cap, st) args v => ⨆ (progPtr : ℕ) (buf : ℕ),
    let st' := stepMachine prog cap st
    ⌜args = [progPtr, cap, buf] ∧ v = st'.1⌝ *
    Assn.list progPtr prog * mStateAssn buf cap st'

private lemma mStateAssn_cons_split (buf cap mode retVal : ℕ) (fr : MFrame) (rest : List MFrame)
    (hle : rest.length + 1 ≤ cap) :
    mStateAssn buf cap (mode, retVal, fr :: rest) =
      Assn.list buf [mode, retVal, rest.length + 1] *
      Assn.list (buf + 3) (flattenFrames rest) *
      Assn.list (buf + 3 + 5 * rest.length) [fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2] *
      Assn.block (buf + 3 + 5 * (rest.length + 1)) (5 * (cap - (rest.length + 1))) := by
  unfold mStateAssn
  simp only [List.length_cons, pure_mul_of_true hle, flattenFrames_cons, Assn.list_append,
    flattenFrames_length]
  ac_rfl

private lemma mStateAssn_pop_combine (buf cap mode retVal : ℕ) (frVals : List ℕ) (rest : List MFrame)
    (h5 : frVals.length = 5) (hle : rest.length + 1 ≤ cap) :
    Assn.list buf [mode, retVal, rest.length] *
    Assn.list (buf + 3) (flattenFrames rest) *
    Assn.list (buf + 3 + 5 * rest.length) frVals *
    Assn.block (buf + 3 + 5 * (rest.length + 1)) (5 * (cap - (rest.length + 1))) ≤
      mStateAssn buf cap (mode, retVal, rest) := by
  unfold mStateAssn
  rw [pure_mul_of_true (by wr_omega : rest.length ≤ cap)]
  have hblk : Assn.list (buf + 3 + 5 * rest.length) frVals ≤
      Assn.block (buf + 3 + 5 * rest.length) 5 := Assn.list_le_block h5
  calc
    Assn.list buf [mode, retVal, rest.length] * Assn.list (buf + 3) (flattenFrames rest) *
        Assn.list (buf + 3 + 5 * rest.length) frVals *
        Assn.block (buf + 3 + 5 * (rest.length + 1)) (5 * (cap - (rest.length + 1)))
      ≤ Assn.list buf [mode, retVal, rest.length] * Assn.list (buf + 3) (flattenFrames rest) *
        Assn.block (buf + 3 + 5 * rest.length) 5 *
        Assn.block (buf + 3 + 5 * (rest.length + 1)) (5 * (cap - (rest.length + 1))) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hblk) le_rfl
    _ = Assn.list buf [mode, retVal, rest.length] * Assn.list (buf + 3) (flattenFrames rest) *
        (Assn.block (buf + 3 + 5 * rest.length) 5 *
         Assn.block (buf + 3 + 5 * rest.length + 5) (5 * (cap - (rest.length + 1)))) := by
      rw [show buf + 3 + 5 * (rest.length + 1) = buf + 3 + 5 * rest.length + 5 by wr_omega]; ac_rfl
    _ = Assn.list buf [mode, retVal, rest.length] * Assn.list (buf + 3) (flattenFrames rest) *
        Assn.block (buf + 3 + 5 * rest.length) (5 * (cap - rest.length)) := by
      rw [← Assn.block_add, show 5 + 5 * (cap - (rest.length + 1)) = 5 * (cap - rest.length) by wr_omega]

private lemma mStateAssn_push_split (buf cap : ℕ) (rest : List MFrame)
    (hlt : rest.length + 1 < cap) :
    Assn.block (buf + 3 + 5 * (rest.length + 1)) (5 * (cap - (rest.length + 1))) =
      Assn.block (buf + 3 + 5 * (rest.length + 1)) 5 *
      Assn.block (buf + 3 + 5 * (rest.length + 2)) (5 * (cap - (rest.length + 2))) := by
  rw [show buf + 3 + 5 * (rest.length + 2) = buf + 3 + 5 * (rest.length + 1) + 5 by wr_omega,
    ← Assn.block_add,
    show 5 + 5 * (cap - (rest.length + 2)) = 5 * (cap - (rest.length + 1)) by wr_omega]

private lemma mStateAssn_push_combine (buf cap mode retVal : ℕ) (fNew fTop : MFrame) (rest : List MFrame)
    (hlt : rest.length + 1 < cap) :
    Assn.list buf [mode, retVal, rest.length + 2] *
    Assn.list (buf + 3) (flattenFrames rest) *
    Assn.list (buf + 3 + 5 * rest.length) [fTop.1, fTop.2.1, fTop.2.2.1, fTop.2.2.2.1, fTop.2.2.2.2] *
    Assn.list (buf + 3 + 5 * (rest.length + 1)) [fNew.1, fNew.2.1, fNew.2.2.1, fNew.2.2.2.1, fNew.2.2.2.2] *
    Assn.block (buf + 3 + 5 * (rest.length + 2)) (5 * (cap - (rest.length + 2))) =
      mStateAssn buf cap (mode, retVal, fNew :: fTop :: rest) := by
  unfold mStateAssn
  simp only [List.length_cons, pure_mul_of_true (by wr_omega : rest.length + 1 + 1 ≤ cap),
    flattenFrames_cons, Assn.list_append, flattenFrames_length, List.length_append,
    List.length_cons, List.length_nil]
  rw [show buf + 3 + (5 * rest.length + (0 + 1 + 1 + 1 + 1 + 1)) = buf + 3 + 5 * (rest.length + 1) by wr_omega,
    show buf + 3 + 5 * (rest.length + 1 + 1) = buf + 3 + 5 * (rest.length + 2) by wr_omega,
    show rest.length + 1 + 1 = rest.length + 2 by wr_omega]
  ac_rfl

private lemma block5_eq_iSup (addr : ℕ) :
    Assn.block addr 5 = ⨆ (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) (v4 : ℕ), Assn.list addr [v0, v1, v2, v3, v4] := by
  unfold Assn.block
  apply le_antisymm
  · refine iSup_le fun xs => Assn.pure_mul_le.mpr fun hlen => ?_
    match xs, hlen with
    | [v0, v1, v2, v3, v4], _ =>
      exact (le_iSup (fun v4 => Assn.list addr [v0, v1, v2, v3, v4]) v4).trans <|
        (le_iSup (fun v3 => ⨆ (v4 : ℕ), Assn.list addr [v0, v1, v2, v3, v4]) v3).trans <|
        (le_iSup (fun v2 => ⨆ (v3 : ℕ) (v4 : ℕ), Assn.list addr [v0, v1, v2, v3, v4]) v2).trans <|
        (le_iSup (fun v1 => ⨆ (v2 : ℕ) (v3 : ℕ) (v4 : ℕ), Assn.list addr [v0, v1, v2, v3, v4]) v1).trans
        (le_iSup (fun v0 => ⨆ (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) (v4 : ℕ), Assn.list addr [v0, v1, v2, v3, v4]) v0)
  · refine iSup_le fun v0 => iSup_le fun v1 => iSup_le fun v2 =>
      iSup_le fun v3 => iSup_le fun v4 => ?_
    exact (pure_mul_of_true (by rfl : ([v0, v1, v2, v3, v4] : List ℕ).length = 5)).symm.le.trans
      (le_iSup (fun xs : List ℕ => ⌜xs.length = 5⌝ * Assn.list addr xs) [v0, v1, v2, v3, v4])

private lemma list3_eq_pts (a x0 x1 x2 : ℕ) :
    Assn.list a [x0, x1, x2] = (a ↦ x0) * ((a + 1) ↦ x1) * ((a + 2) ↦ x2) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma list5_eq_pts (a x0 x1 x2 x3 x4 : ℕ) :
    Assn.list a [x0, x1, x2, x3, x4] =
      (a ↦ x0) * ((a + 1) ↦ x1) * ((a + 2) ↦ x2) * ((a + 3) ↦ x3) * ((a + 4) ↦ x4) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma block5_eq_pts (addr : ℕ) :
    Assn.block addr 5 =
      ⨆ (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) (v4 : ℕ),
        (addr ↦ v0) * ((addr + 1) ↦ v1) * ((addr + 2) ↦ v2) * ((addr + 3) ↦ v3) * ((addr + 4) ↦ v4) := by
  rw [block5_eq_iSup]
  simp only [list5_eq_pts]

set_option maxHeartbeats 800000 in
theorem evalStepMode0_meets {w : ℕ} {prog : Program} {f unpairP : ℕ}
    (hp : prog.procs[f]? = some (evalStepMode0 unpairP))
    (hUnpair : Meets w prog unpairP (wramUnpairSpec w)) :
    Meets w prog f (evalStepModeSpec w (some 0)) := by
  sep_enter ⟨code, cap, st⟩ with hV hB hReq hcodeP hbufP hcapP hw8
  have hES_def : evalStepCost cap = 110 * (Nat.size cap + 1) + 320 := rfl
  rcases st with ⟨mode, retVal, stack⟩
  have hmode0 : mode = 0 := hReq 0 rfl
  subst hmode0
  rcases hB with ⟨_, hret_le, hlen_le, hfrs⟩
  cases stack with
  | nil =>
    unfold mStateAssn
    rw [pure_mul_of_true hlen_le]
    sep_apply (list3_eq_pts buf 0 retVal 0).le
    sep_step -- sp := mem[buf + 2]
    sep_step -- if sp == 0 (else branch auto-closed)
    sep_step; sep_step
    have hst_eq : stepMachine code cap (0, retVal, []) = (3, 0, []) := by simp [stepMachine]
    have hret_eq : (stepMachine code cap (0, retVal, [])).1 = 3 := congrArg Prod.fst hst_eq
    sep_apply (list3_eq_pts buf 3 0 0).symm.le
    have hrefold : Assn.list buf [3, 0, 0] * Assn.list (buf + 3) (flattenFrames []) *
        Assn.block (buf + 3 + 5 * ([] : List MFrame).length) (5 * (cap - ([] : List MFrame).length)) =
        mStateAssn buf cap (3, 0, []) := by
      unfold mStateAssn; dsimp only; rw [pure_mul_of_true (by simp)]; rfl
    sep_apply hrefold.le
    rw [← hst_eq]
    sep_run
  | cons fr rest =>
    rcases fr with ⟨node, phase, arg, aux1, aux2⟩
    have hfr := hfrs _ List.mem_cons_self
    have hnd := hV.2.2 node hfr.1
    have h3node : 3 * node + 2 < code.length := by have := hV.1; wr_omega
    have hsz_arg : Nat.size arg ≤ Nat.size cap := Nat.size_le_size hfr.2.2.1
    have hsp_le : rest.length + 1 ≤ cap := by simpa using hlen_le
    sep_apply (mStateAssn_cons_split buf cap 0 retVal (node, phase, arg, aux1, aux2) rest hsp_le).le
    sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1)).le
    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).le
    sep_step -- sp := mem[buf + 2]
    sep_step -- if sp == 0 (then branch auto-closed)
    · sep_step -- top := ...
      subst htop
      sep_step -- node := mem[top]
      sep_step -- arg := mem[top + 2]
      sep_step -- tag := mem[progPtr + 3 * node]
      sep_step -- a1 := mem[progPtr + 3 * node + 1]
      have htag_eq : code[3 * node]'(by wr_omega) = code.getD (3 * node) 0 :=
        (List.getD_eq_getElem _ 0 _).symm
      have ha1_eq : code[3 * node + 1]'(by wr_omega) = code.getD (3 * node + 1) 0 :=
        (List.getD_eq_getElem _ 0 _).symm
      rw [htag_eq] at htag; rw [ha1_eq] at ha1; subst htag ha1
      sep_step -- if tag == 0
      · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
            (1, 0, rest) := by unfold stepMachine; dsimp only; rw [ite_eq_left rfl, ite_eq_left hcond_1]
        have hret_eq := congrArg Prod.fst hst_eq
        sep_step; sep_step; sep_step
        sep_apply (list3_eq_pts buf 1 0 rest.length).symm.le
        sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
        sep_apply (mStateAssn_pop_combine buf cap 1 0 [node, phase, arg, aux1, aux2] rest rfl hsp_le)
        rw [← hst_eq]; sep_run
      · sep_step -- if tag == 1
        · sep_step -- if arg < cap
          · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (1, arg + 1, rest) := by
              unfold stepMachine; dsimp only; rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_left hcond_2, ite_eq_left hcond_3]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_step; sep_step; sep_step
            sep_apply (list3_eq_pts buf 1 (arg + 1) rest.length).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
            sep_apply (mStateAssn_pop_combine buf cap 1 (arg + 1) [node, phase, arg, aux1, aux2] rest rfl hsp_le)
            rw [← hst_eq]; sep_run
          · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
              unfold stepMachine; dsimp only
              rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_left hcond_2, ite_eq_right (by wr_omega)]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_step; sep_step
            sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
            sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
            rw [← hst_eq]; sep_run
        · sep_step -- if tag == 2
          · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (1, (Nat.unpair arg).1, rest) := by
              unfold stepMachine; dsimp only; rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_left hcond_3]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_step -- v := unpairP(arg, 0)
            simp only [↓reduceIte] at hv; subst hv
            sep_step; sep_step; sep_step
            sep_apply (list3_eq_pts buf 1 (Nat.unpair arg).1 rest.length).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
            sep_apply (mStateAssn_pop_combine buf cap 1 (Nat.unpair arg).1 [node, phase, arg, aux1, aux2] rest rfl hsp_le)
            rw [← hst_eq]; sep_run
          · sep_step -- if tag == 3
            · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                  (1, (Nat.unpair arg).2, rest) := by
                unfold stepMachine; dsimp only
                rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_left hcond_4]
              have hret_eq := congrArg Prod.fst hst_eq
              sep_step -- v := unpairP(arg, 1)
              simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hv; subst hv
              sep_step; sep_step; sep_step
              sep_apply (list3_eq_pts buf 1 (Nat.unpair arg).2 rest.length).symm.le
              sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
              sep_apply (mStateAssn_pop_combine buf cap 1 (Nat.unpair arg).2 [node, phase, arg, aux1, aux2] rest rfl hsp_le)
              rw [← hst_eq]; sep_run
            · sep_step -- if tag == 4
              · sep_step -- if sp < cap
                · have hlt_sp : rest.length + 1 < cap := by wr_omega
                  have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                      (0, retVal, (code.getD (3 * node + 1) 0, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest) := by
                    unfold stepMachine; dsimp only
                    rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                      ite_eq_left hcond_5, ite_eq_left (by simp; exact hlt_sp)]
                  have hret_eq := congrArg Prod.fst hst_eq
                  sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
                  sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
                  sep_step; sep_step; sep_step; sep_step -- top updates + nxt
                  subst hnxt
                  sep_step; sep_step; sep_step; sep_step; sep_step -- nxt[0..4]
                  sep_step -- mem[buf + 2] := sp + 1
                  sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
                  sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 1 arg 0 0).symm.le
                  sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 1) 0) 0 arg 0 0).symm.le
                  sep_apply (mStateAssn_push_combine buf cap 0 retVal
                    (code.getD (3 * node + 1) 0, 0, arg, 0, 0) (node, 1, arg, 0, 0) rest hlt_sp).le
                  rw [← hst_eq]; sep_run
                · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                      (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                    unfold stepMachine; dsimp only
                    rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                      ite_eq_left hcond_5, ite_eq_right (by simp; wr_omega)]
                  have hret_eq := congrArg Prod.fst hst_eq
                  sep_step; sep_step
                  sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                  sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                  sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                  rw [← hst_eq]; sep_run
              · sep_step -- if tag == 5
                · sep_step -- a2 := mem[progPtr + 3 * node + 2]
                  have ha2_eq : code[3 * node + 2]'(by wr_omega) = code.getD (3 * node + 2) 0 :=
                    (List.getD_eq_getElem _ 0 _).symm
                  rw [ha2_eq] at ha2; subst ha2
                  sep_step -- if sp < cap
                  · have hlt_sp : rest.length + 1 < cap := by wr_omega
                    have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                        (0, retVal, (code.getD (3 * node + 2) 0, 0, arg, 0, 0) :: (node, 1, arg, 0, 0) :: rest) := by
                      unfold stepMachine; dsimp only
                      rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                        ite_eq_right hcond_5, ite_eq_left hcond_6, ite_eq_left (by simp; exact hlt_sp)]
                    have hret_eq := congrArg Prod.fst hst_eq
                    sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
                    sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
                    sep_step; sep_step; sep_step; sep_step
                    subst hnxt
                    sep_step; sep_step; sep_step; sep_step; sep_step
                    sep_step
                    sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 1 arg 0 0).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 2) 0) 0 arg 0 0).symm.le
                    sep_apply (mStateAssn_push_combine buf cap 0 retVal
                      (code.getD (3 * node + 2) 0, 0, arg, 0, 0) (node, 1, arg, 0, 0) rest hlt_sp).le
                    rw [← hst_eq]; sep_run
                  · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                        (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                      unfold stepMachine; dsimp only
                      rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                        ite_eq_right hcond_5, ite_eq_left hcond_6, ite_eq_right (by simp; wr_omega)]
                    have hret_eq := congrArg Prod.fst hst_eq
                    sep_step; sep_step
                    sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                    sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                    rw [← hst_eq]; sep_run
                · sep_step -- if tag == 6
                  · sep_step -- a := unpairP(arg, 0)
                    simp only [↓reduceIte] at ha; subst ha
                    sep_step -- n := unpairP(arg, 1)
                    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hn; subst hn
                    sep_step -- if sp < cap
                    · have hlt_sp : rest.length + 1 < cap := by wr_omega
                      have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                          (0, retVal, (code.getD (3 * node + 1) 0, 0, (Nat.unpair arg).1, 0, 0) ::
                            (node, 1, (Nat.unpair arg).2, (Nat.unpair arg).1, 0) :: rest) := by
                        unfold stepMachine; dsimp only
                        rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                          ite_eq_right hcond_5, ite_eq_right hcond_6, ite_eq_left hcond_7, ite_eq_left (by simp; exact hlt_sp)]
                      have hret_eq := congrArg Prod.fst hst_eq
                      sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
                      sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
                      sep_step; sep_step; sep_step; sep_step; sep_step
                      subst hnxt
                      sep_step; sep_step; sep_step; sep_step; sep_step
                      sep_step
                      sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
                      sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 1 (Nat.unpair arg).2 (Nat.unpair arg).1 0).symm.le
                      sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 1) 0) 0 (Nat.unpair arg).1 0 0).symm.le
                      sep_apply (mStateAssn_push_combine buf cap 0 retVal
                        (code.getD (3 * node + 1) 0, 0, (Nat.unpair arg).1, 0, 0)
                        (node, 1, (Nat.unpair arg).2, (Nat.unpair arg).1, 0) rest hlt_sp).le
                      rw [← hst_eq]; sep_run
                    · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                          (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                        unfold stepMachine; dsimp only
                        rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                          ite_eq_right hcond_5, ite_eq_right hcond_6, ite_eq_left hcond_7, ite_eq_right (by simp; wr_omega)]
                      have hret_eq := congrArg Prod.fst hst_eq
                      sep_step; sep_step
                      sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                      sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                      sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                      rw [← hst_eq]; sep_run
                  · sep_step -- if tag == 7
                    · sep_step -- a := unpairP(arg, 0)
                      simp only [↓reduceIte] at ha; subst ha
                      sep_step -- m := unpairP(arg, 1)
                      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hm; subst hm
                      sep_step -- if sp < cap
                      · have hlt_sp : rest.length + 1 < cap := by wr_omega
                        have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                            (0, retVal, (code.getD (3 * node + 1) 0, 0, arg, 0, 0) ::
                              (node, 1, (Nat.unpair arg).2, (Nat.unpair arg).1, 0) :: rest) := by
                          unfold stepMachine; dsimp only
                          rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                            ite_eq_right hcond_5, ite_eq_right hcond_6, ite_eq_right hcond_7, ite_eq_left hcond_8,
                            ite_eq_left (by simp; exact hlt_sp)]
                        have hret_eq := congrArg Prod.fst hst_eq
                        sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
                        sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
                        sep_step; sep_step; sep_step; sep_step; sep_step
                        subst hnxt
                        sep_step; sep_step; sep_step; sep_step; sep_step
                        sep_step
                        sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
                        sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 1 (Nat.unpair arg).2 (Nat.unpair arg).1 0).symm.le
                        sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 1) 0) 0 arg 0 0).symm.le
                        sep_apply (mStateAssn_push_combine buf cap 0 retVal
                          (code.getD (3 * node + 1) 0, 0, arg, 0, 0)
                          (node, 1, (Nat.unpair arg).2, (Nat.unpair arg).1, 0) rest hlt_sp).le
                        rw [← hst_eq]; sep_run
                      · have hst_eq : stepMachine code cap (0, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                            (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                          unfold stepMachine; dsimp only
                          rw [ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3, ite_eq_right hcond_4,
                            ite_eq_right hcond_5, ite_eq_right hcond_6, ite_eq_right hcond_7, ite_eq_left hcond_8,
                            ite_eq_right (by simp; wr_omega)]
                        have hret_eq := congrArg Prod.fst hst_eq
                        sep_step; sep_step
                        sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                        sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                        sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                        rw [← hst_eq]; sep_run

set_option maxHeartbeats 800000 in
theorem evalStepMode1_meets {w : ℕ} {prog : Program} {f pairCapP : ℕ}
    (hp : prog.procs[f]? = some (evalStepMode1 pairCapP))
    (hPair : Meets w prog pairCapP (wramPairCappedSpec w)) :
    Meets w prog f (evalStepModeSpec w (some 1)) := by
  sep_enter ⟨code, cap, st⟩ with hV hB hReq hcodeP hbufP hcapP hw8
  have hES_def : evalStepCost cap = 110 * (Nat.size cap + 1) + 320 := rfl
  rcases st with ⟨mode, retVal, stack⟩
  have hmode1 : mode = 1 := hReq 1 rfl
  subst hmode1
  rcases hB with ⟨_, hret_le, hlen_le, hfrs⟩
  cases stack with
  | nil =>
    unfold mStateAssn
    rw [pure_mul_of_true hlen_le]
    sep_apply (list3_eq_pts buf 1 retVal 0).le
    sep_step; sep_step -- retVal, sp
    sep_step -- if sp == 0 (else branch auto-closed)
    sep_step
    have hst_eq : stepMachine code cap (1, retVal, []) = (2, retVal, []) := by simp [stepMachine]
    have hret_eq := congrArg Prod.fst hst_eq
    sep_apply (list3_eq_pts buf 2 retVal 0).symm.le
    have hrefold : Assn.list buf [2, retVal, 0] * Assn.list (buf + 3) (flattenFrames []) *
        Assn.block (buf + 3 + 5 * ([] : List MFrame).length) (5 * (cap - ([] : List MFrame).length)) =
        mStateAssn buf cap (2, retVal, []) := by
      unfold mStateAssn; dsimp only; rw [pure_mul_of_true (by simp)]; rfl
    sep_apply hrefold.le
    rw [← hst_eq]; sep_run
  | cons fr rest =>
    rcases fr with ⟨node, phase, arg, aux1, aux2⟩
    have hfr := hfrs _ List.mem_cons_self
    dsimp only at hfr
    have hnd := hV.2.2 node hfr.1
    have h3node : 3 * node + 2 < code.length := by have := hV.1; wr_omega
    have hsp_le : rest.length + 1 ≤ cap := by simpa using hlen_le
    sep_apply (mStateAssn_cons_split buf cap 1 retVal (node, phase, arg, aux1, aux2) rest hsp_le).le
    sep_apply (list3_eq_pts buf 1 retVal (rest.length + 1)).le
    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).le
    sep_step; sep_step -- retVal, sp
    sep_step -- if sp == 0 (then branch auto-closed)
    · sep_step -- top
      subst htop
      sep_step; sep_step; sep_step; sep_step; sep_step -- node, phase, arg, aux1, aux2
      sep_step; sep_step; sep_step -- tag, a1, a2
      have htag_eq : code[3 * node]'(by wr_omega) = code.getD (3 * node) 0 :=
        (List.getD_eq_getElem _ 0 _).symm
      have ha1_eq : code[3 * node + 1]'(by wr_omega) = code.getD (3 * node + 1) 0 :=
        (List.getD_eq_getElem _ 0 _).symm
      have ha2_eq : code[3 * node + 2]'(by wr_omega) = code.getD (3 * node + 2) 0 :=
        (List.getD_eq_getElem _ 0 _).symm
      rw [htag_eq] at htag; rw [ha1_eq] at ha1; rw [ha2_eq] at ha2
      subst htag ha1 ha2
      sep_step -- if tag == 4
      · sep_step -- if phase == 1
        · sep_step -- if sp < cap
          · have hlt_sp : rest.length + 1 < cap := by wr_omega
            have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (0, retVal, (code.getD (3 * node + 2) 0, 0, arg, 0, 0) ::
                  (node, 2, arg, retVal, 0) :: rest) := by
              unfold stepMachine; dsimp only
              rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left hcond_1, ite_eq_left hcond_2,
                ite_eq_left (by simp; exact hlt_sp)]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
            sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
            sep_step; sep_step; sep_step; sep_step
            subst hnxt
            sep_step; sep_step; sep_step; sep_step; sep_step
            sep_step; sep_step
            sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 2 arg retVal 0).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 2) 0) 0 arg 0 0).symm.le
            sep_apply (mStateAssn_push_combine buf cap 0 retVal
              (code.getD (3 * node + 2) 0, 0, arg, 0, 0) (node, 2, arg, retVal, 0) rest hlt_sp).le
            rw [← hst_eq]; sep_run
          · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
              unfold stepMachine; dsimp only
              rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left hcond_1, ite_eq_left hcond_2,
                ite_eq_right (by simp; wr_omega)]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_step; sep_step
            sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
            sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
            rw [← hst_eq]; sep_run
        · sep_step -- pr := pairCapP(aux1, retVal, cap)
          sep_step -- if pr
          · have hple : Nat.pair aux1 retVal ≤ cap := by
              by_contra h; rw [ite_eq_right h] at hpr; exact hcond_3 hpr
            have hpr_eq : pr = Nat.pair aux1 retVal + 1 := hpr.trans (ite_eq_left hple)
            have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (1, Nat.pair aux1 retVal, rest) := by
              unfold stepMachine; dsimp only
              rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left hcond_1, ite_eq_right hcond_2, ite_eq_left hple]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_step; sep_step; sep_step
            rw [show pr - 1 = Nat.pair aux1 retVal by wr_omega]
            sep_apply (list3_eq_pts buf 1 (Nat.pair aux1 retVal) rest.length).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
            sep_apply (mStateAssn_pop_combine buf cap 1 (Nat.pair aux1 retVal) [node, phase, arg, aux1, aux2] rest rfl hsp_le)
            rw [← hst_eq]; sep_run
          · have hpgt : ¬ Nat.pair aux1 retVal ≤ cap := by
              intro h; rw [ite_eq_left h] at hpr; wr_omega
            have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
              unfold stepMachine; dsimp only
              rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left hcond_1, ite_eq_right hcond_2, ite_eq_right hpgt]
            have hret_eq := congrArg Prod.fst hst_eq
            sep_step; sep_step
            sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
            sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
            sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
            rw [← hst_eq]; sep_run
      · sep_step -- if tag == 5
        · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
              (0, retVal, (code.getD (3 * node + 1) 0, 0, retVal, 0, 0) :: rest) := by
            unfold stepMachine; dsimp only
            rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_left hcond_2]
          have hret_eq := congrArg Prod.fst hst_eq
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1)).symm.le
          sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) (code.getD (3 * node + 1) 0) 0 retVal 0 0).symm.le
          sep_apply (mStateAssn_cons_split buf cap 0 retVal (code.getD (3 * node + 1) 0, 0, retVal, 0, 0) rest hsp_le).symm.le
          rw [← hst_eq]; sep_run
        · sep_step -- if tag == 6
          · sep_step -- if aux2 == arg
            · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                  (1, retVal, rest) := by
                unfold stepMachine; dsimp only
                rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                  ite_eq_left hcond_3, ite_eq_left hcond_4]
              have hret_eq := congrArg Prod.fst hst_eq
              sep_step; sep_step
              sep_apply (list3_eq_pts buf 1 retVal rest.length).symm.le
              sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
              sep_apply (mStateAssn_pop_combine buf cap 1 retVal [node, phase, arg, aux1, aux2] rest rfl hsp_le)
              rw [← hst_eq]; sep_run
            · sep_step -- p1 := pairCapP(aux2, retVal, cap)
              sep_step -- if p1
              · have hp1le : Nat.pair aux2 retVal ≤ cap := by
                  by_contra h; rw [ite_eq_right h] at hp1; exact hcond_5 hp1
                have hp1_eq : p1 = Nat.pair aux2 retVal + 1 := hp1.trans (ite_eq_left hp1le)
                sep_step -- p2 := pairCapP(aux1, p1 - 1, cap)
                sep_step -- if p2
                · have hp2le : Nat.pair aux1 (Nat.pair aux2 retVal) ≤ cap := by
                    by_contra h
                    rw [show p1 - 1 = Nat.pair aux2 retVal by wr_omega, ite_eq_right h] at hp2
                    exact hcond_6 hp2
                  have hp2_eq : p2 = Nat.pair aux1 (Nat.pair aux2 retVal) + 1 := by
                    rw [show p1 - 1 = Nat.pair aux2 retVal by wr_omega] at hp2
                    exact hp2.trans (ite_eq_left hp2le)
                  sep_step -- if sp < cap
                  · have hlt_sp : rest.length + 1 < cap := by wr_omega
                    have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                        (0, retVal, (code.getD (3 * node + 2) 0, 0, Nat.pair aux1 (Nat.pair aux2 retVal), 0, 0) ::
                          (node, 1, arg, aux1, aux2 + 1) :: rest) := by
                      unfold stepMachine; dsimp only
                      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                        ite_eq_left hcond_3, ite_eq_right hcond_4, ite_eq_left hp1le, ite_eq_left hp2le,
                        ite_eq_left (by simp; exact hlt_sp)]
                    have hret_eq := congrArg Prod.fst hst_eq
                    sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
                    sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
                    sep_step; sep_step; sep_step
                    subst hnxt
                    sep_step; sep_step; sep_step; sep_step; sep_step
                    sep_step; sep_step
                    rw [show p2 - 1 = Nat.pair aux1 (Nat.pair aux2 retVal) by wr_omega]
                    sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 1 arg aux1 (aux2 + 1)).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 2) 0) 0 (Nat.pair aux1 (Nat.pair aux2 retVal)) 0 0).symm.le
                    sep_apply (mStateAssn_push_combine buf cap 0 retVal
                      (code.getD (3 * node + 2) 0, 0, Nat.pair aux1 (Nat.pair aux2 retVal), 0, 0)
                      (node, 1, arg, aux1, aux2 + 1) rest hlt_sp).le
                    rw [← hst_eq]; sep_run
                  · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                        (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                      unfold stepMachine; dsimp only
                      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                        ite_eq_left hcond_3, ite_eq_right hcond_4, ite_eq_left hp1le, ite_eq_left hp2le,
                        ite_eq_right (by simp; wr_omega)]
                    have hret_eq := congrArg Prod.fst hst_eq
                    sep_step; sep_step
                    sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                    sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                    rw [← hst_eq]; sep_run
                · have hp2gt : ¬ Nat.pair aux1 (Nat.pair aux2 retVal) ≤ cap := by
                    intro h; rw [show p1 - 1 = Nat.pair aux2 retVal by wr_omega, ite_eq_left h] at hp2; wr_omega
                  have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                      (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                    unfold stepMachine; dsimp only
                    rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                      ite_eq_left hcond_3, ite_eq_right hcond_4, ite_eq_left hp1le, ite_eq_right hp2gt]
                  have hret_eq := congrArg Prod.fst hst_eq
                  sep_step; sep_step
                  sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                  sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                  sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                  rw [← hst_eq]; sep_run
              · have hp1gt : ¬ Nat.pair aux2 retVal ≤ cap := by
                  intro h; rw [ite_eq_left h] at hp1; wr_omega
                have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                    (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                  unfold stepMachine; dsimp only
                  rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                    ite_eq_left hcond_3, ite_eq_right hcond_4, ite_eq_right hp1gt]
                have hret_eq := congrArg Prod.fst hst_eq
                sep_step; sep_step
                sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                rw [← hst_eq]; sep_run
          · sep_step -- if tag == 7
            · sep_step -- if retVal == 0
              · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                    (1, arg, rest) := by
                  unfold stepMachine; dsimp only
                  rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                    ite_eq_right hcond_3, ite_eq_left hcond_4, ite_eq_left hcond_5]
                have hret_eq := congrArg Prod.fst hst_eq
                sep_step; sep_step; sep_step
                sep_apply (list3_eq_pts buf 1 arg rest.length).symm.le
                sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                sep_apply (mStateAssn_pop_combine buf cap 1 arg [node, phase, arg, aux1, aux2] rest rfl hsp_le)
                rw [← hst_eq]; sep_run
              · sep_step -- if arg < cap
                · sep_step -- m2 := arg + 1
                  sep_step -- pr := pairCapP(aux1, m2, cap)
                  sep_step -- if pr
                  · have hple : Nat.pair aux1 (arg + 1) ≤ cap := by
                      by_contra h; rw [ite_eq_right h] at hpr; exact hcond_7 hpr
                    have hpr_eq : pr = Nat.pair aux1 (arg + 1) + 1 := hpr.trans (ite_eq_left hple)
                    sep_step -- if sp < cap
                    · have hlt_sp : rest.length + 1 < cap := by wr_omega
                      have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                          (0, retVal, (code.getD (3 * node + 1) 0, 0, Nat.pair aux1 (arg + 1), 0, 0) ::
                            (node, 1, arg + 1, aux1, 0) :: rest) := by
                        unfold stepMachine; dsimp only
                        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                          ite_eq_right hcond_3, ite_eq_left hcond_4, ite_eq_right hcond_5, ite_eq_left hcond_6,
                          ite_eq_left hple, ite_eq_left (by simp; exact hlt_sp)]
                      have hret_eq := congrArg Prod.fst hst_eq
                      sep_apply (mStateAssn_push_split buf cap rest hlt_sp).le
                      sep_apply (block5_eq_pts (buf + 3 + 5 * (rest.length + 1))).le
                      sep_step; sep_step; sep_step; sep_step
                      subst hnxt
                      sep_step; sep_step; sep_step; sep_step; sep_step
                      sep_step; sep_step
                      rw [show pr - 1 = Nat.pair aux1 (arg + 1) by wr_omega]
                      sep_apply (list3_eq_pts buf 0 retVal (rest.length + 1 + 1)).symm.le
                      sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node 1 (arg + 1) aux1 0).symm.le
                      sep_apply (list5_eq_pts (buf + 3 + 5 * (rest.length + 1)) (code.getD (3 * node + 1) 0) 0 (Nat.pair aux1 (arg + 1)) 0 0).symm.le
                      sep_apply (mStateAssn_push_combine buf cap 0 retVal
                        (code.getD (3 * node + 1) 0, 0, Nat.pair aux1 (arg + 1), 0, 0)
                        (node, 1, arg + 1, aux1, 0) rest hlt_sp).le
                      rw [← hst_eq]; sep_run
                    · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                          (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                        unfold stepMachine; dsimp only
                        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                          ite_eq_right hcond_3, ite_eq_left hcond_4, ite_eq_right hcond_5, ite_eq_left hcond_6,
                          ite_eq_left hple, ite_eq_right (by simp; wr_omega)]
                      have hret_eq := congrArg Prod.fst hst_eq
                      sep_step; sep_step
                      sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                      sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                      sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                      rw [← hst_eq]; sep_run
                  · have hpgt : ¬ Nat.pair aux1 (arg + 1) ≤ cap := by
                      intro h; rw [ite_eq_left h] at hpr; wr_omega
                    have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                        (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                      unfold stepMachine; dsimp only
                      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                        ite_eq_right hcond_3, ite_eq_left hcond_4, ite_eq_right hcond_5, ite_eq_left hcond_6,
                        ite_eq_right hpgt]
                    have hret_eq := congrArg Prod.fst hst_eq
                    sep_step; sep_step
                    sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                    sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                    sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                    rw [← hst_eq]; sep_run
                · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                      (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                    unfold stepMachine; dsimp only
                    rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                      ite_eq_right hcond_3, ite_eq_left hcond_4, ite_eq_right hcond_5, ite_eq_right (by wr_omega)]
                  have hret_eq := congrArg Prod.fst hst_eq
                  sep_step; sep_step
                  sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
                  sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
                  sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
                  rw [← hst_eq]; sep_run
            · have hst_eq : stepMachine code cap (1, retVal, (node, phase, arg, aux1, aux2) :: rest) =
                  (3, 0, (node, phase, arg, aux1, aux2) :: rest) := by
                unfold stepMachine; dsimp only
                rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hcond_1, ite_eq_right hcond_2,
                  ite_eq_right hcond_3, ite_eq_right hcond_4]
              have hret_eq := congrArg Prod.fst hst_eq
              sep_step; sep_step
              sep_apply (list3_eq_pts buf 3 0 (rest.length + 1)).symm.le
              sep_apply (list5_eq_pts (buf + 3 + 5 * rest.length) node phase arg aux1 aux2).symm.le
              sep_apply (mStateAssn_cons_split buf cap 3 0 (node, phase, arg, aux1, aux2) rest hsp_le).symm.le
              rw [← hst_eq]; sep_run

theorem evalCodeStep_meets {w : ℕ} {prog : Program} {f step0P step1P : ℕ}
    (hp : prog.procs[f]? = some (evalCodeStep step0P step1P))
    (h0 : Meets w prog step0P (evalStepModeSpec w (some 0)))
    (h1 : Meets w prog step1P (evalStepModeSpec w (some 1))) :
    Meets w prog f ((evalStepModeSpec w none).withCost fun _ _ => 40) := by
  sep_enter ⟨code, cap, st⟩ with hV hB _ hcodeP hbufP hcapP hw8
  rcases st with ⟨m0, retVal, stack⟩
  have hlen_le := hB.2.2.1
  have hrefold :
      Assn.list buf [m0, retVal, stack.length] *
      Assn.list (buf + 3) (flattenFrames stack) *
      Assn.block (buf + 3 + 5 * stack.length) (5 * (cap - stack.length)) =
      mStateAssn buf cap (m0, retVal, stack) := by
    unfold mStateAssn; rw [pure_mul_of_true hlen_le]
  sep_apply hrefold.symm.le
  sep_step -- mode := mem[buf]
  simp only [List.getElem_cons_zero] at hmode; subst hmode
  sep_step -- if mode == 0
  · sep_apply hrefold.le
    have hreq0 : ∀ m, some 0 = some m → mode = m := by intro m hm; cases hm; exact hcond
    sep_step -- r := step0P(progPtr, cap, buf)
    sep_run
  · sep_step -- if mode == 1
    · sep_apply hrefold.le
      have hreq1 : ∀ m, some 1 = some m → mode = m := by intro m hm; cases hm; exact hcond_1
      sep_step -- r := step1P(progPtr, cap, buf)
      sep_run
    · sep_apply hrefold.le
      have hst_eq : stepMachine code cap (mode, retVal, stack) = (mode, retVal, stack) := by
        simp [stepMachine, hcond, hcond_1]
      sep_run

/-- Universal capped bytecode evaluator: runs `runMachine code cap x` in `3 + 5 * cap` words
at `buf` and returns `y + 1` on `some y` or `0` on `none`. -/
wram_def evalCodeCapped (stepP : ℕ) (progPtr, x, cap, buf) {
  if cap == 0 {
    return 0
  } else {
    if cap < x {
      return 0
    } else {
      mem[buf] := 0
      mem[buf + 1] := 0
      mem[buf + 2] := 1
      mem[buf + 3] := 0
      mem[buf + 4] := 0
      mem[buf + 5] := x
      mem[buf + 6] := 0
      mem[buf + 7] := 0
      for step in 0 .. cap {
        _m := stepP(progPtr, cap, buf)
      }
      mode := mem[buf]
      if mode == 2 {
        rv := mem[buf + 1]
        return rv + 1
      } else {
        return 0
      }
    }
  }
}

/-- Total time cost of `evalCodeCapped` at cap `cap`. -/
def evalCodeCappedCost (cap : ℕ) : ℕ :=
  cap * (evalStepCost cap + 75) + 120

/-- Specification of `evalCodeCapped`. -/
def evalCodeCappedSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (code, x, cap) args => ⨆ (progPtr : ℕ) (buf : ℕ),
    ⌜args = [progPtr, x, cap, buf] ∧
      CodeProgValid code ∧
      progPtr + code.length < 2 ^ w ∧
      buf + 3 + 5 * cap < 2 ^ w ∧
      x < 2 ^ w ∧ cap + 1 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list progPtr code * Assn.block buf (3 + 5 * cap) * $ (evalCodeCappedCost cap : ℤ)
  post := fun (code, x, cap) args v => ⨆ (progPtr : ℕ) (buf : ℕ),
    ⌜args = [progPtr, x, cap, buf] ∧
      v = match runMachine code cap x with | some y => y + 1 | none => 0⌝ *
    Assn.list progPtr code * Assn.block buf (3 + 5 * cap)

theorem evalCodeCapped_meets {w : ℕ} {prog : Program} {f stepP : ℕ}
    (hp : prog.procs[f]? = some (evalCodeCapped stepP))
    (hStep : Meets w prog stepP ((evalStepModeSpec w none).withCost fun _ _ => 40)) :
    Meets w prog f (evalCodeCappedSpec w) := by
  sep_enter ⟨code, x, cap⟩ with hV hcodeP hbufP hxP hcapP hw8
  have hEC_z : ((cap : ℤ) - (0 : ℕ)) * ((evalStepCost cap : ℤ) + 65) + 10 * (cap : ℤ) + 120 =
      (evalCodeCappedCost cap : ℤ) := by
    unfold evalCodeCappedCost; push_cast; ring
  have hEC_ge : 120 ≤ evalCodeCappedCost cap := by unfold evalCodeCappedCost; wr_omega
  sep_step -- if cap == 0
  · have hout : (match runMachine code 0 x with | some y => y + 1 | none => 0) = 0 := by
      simp [runMachine]
    subst hcond; sep_run
  · sep_step -- if cap < x
    · have hout : (match runMachine code cap x with | some y => y + 1 | none => 0) = 0 := by
        unfold runMachine; rw [ite_eq_right (by wr_omega)]
      sep_run
    · have hcap1 : 1 ≤ cap := by wr_omega
      have hxle : x ≤ cap := by wr_omega
      have hsplit : Assn.block buf (3 + 5 * cap) =
          Assn.block buf 3 * Assn.block (buf + 3) 5 * Assn.block (buf + 8) (5 * (cap - 1)) := by
        rw [show buf + 8 = buf + 3 + 5 by wr_omega,
          ← Assn.block_add, ← Assn.block_add,
          show 3 + 5 + 5 * (cap - 1) = 3 + 5 * cap by wr_omega]
      have hblk3 : Assn.block buf 3 = ⨆ (a0 : ℕ) (a1 : ℕ) (a2 : ℕ), Assn.list buf [a0, a1, a2] := by
        unfold Assn.block
        apply le_antisymm
        · refine iSup_le fun xs => Assn.pure_mul_le.mpr fun hlen => ?_
          match xs, hlen with
          | [a0, a1, a2], _ =>
            exact (le_iSup (fun a2 => Assn.list buf [a0, a1, a2]) a2).trans <|
              (le_iSup (fun a1 => ⨆ (a2 : ℕ), Assn.list buf [a0, a1, a2]) a1).trans
              (le_iSup (fun a0 => ⨆ (a1 : ℕ) (a2 : ℕ), Assn.list buf [a0, a1, a2]) a0)
        · refine iSup_le fun a0 => iSup_le fun a1 => iSup_le fun a2 => ?_
          exact (pure_mul_of_true (by rfl : ([a0, a1, a2] : List ℕ).length = 3)).symm.le.trans
            (le_iSup (fun xs : List ℕ => ⌜xs.length = 3⌝ * Assn.list buf xs) [a0, a1, a2])
      sep_apply hsplit.le
      sep_apply hblk3.le
      sep_apply (block5_eq_iSup (buf + 3)).le
      sep_step; sep_step; sep_step -- buf[0..2]
      sep_step; sep_step; sep_step; sep_step; sep_step -- buf[3..7]
      have hinit_assn :
          Assn.list buf [0, 0, 1] * Assn.list (buf + 3) [0, 0, x, 0, 0] *
          Assn.block (buf + 8) (5 * (cap - 1)) = mStateAssn buf cap (initMState x) := by
        unfold mStateAssn initMState flattenFrames
        simp only [List.length_singleton, pure_mul_of_true hcap1, List.reverse_singleton,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
      sep_apply hinit_assn.le
      have hinit_B : MStateBounded (code.length / 3) cap (initMState x) := by
        unfold MStateBounded initMState
        dsimp only
        refine ⟨by wr_omega, by wr_omega, by simp; wr_omega, fun fr hfr => ?_⟩
        simp only [List.mem_singleton] at hfr; subst hfr
        dsimp only
        exact ⟨hV.2.1, by wr_omega, hxle, by wr_omega, by wr_omega⟩
      have hiter_B : ∀ k, MStateBounded (code.length / 3) cap ((stepMachine code cap)^[k] (initMState x)) := fun k => by
        induction k with
        | zero => exact hinit_B
        | succ j ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded hV ih
      sep_for (fun step (m_t : ℕ) =>
        ⟨[progPtr, x, cap, buf, step, m_t, 0, 0], step ≤ cap,
          (cap - step) * (evalStepCost cap + 65) + 45,
          [Assn.list progPtr code,
           mStateAssn buf cap ((stepMachine code cap)^[step] (initMState x))]⟩) with m_t
      · have hB_step := hiter_B step
        have hreq_none : ∀ m, (none : Option ℕ) = some m →
            ((stepMachine code cap)^[step] (initMState x)).1 = m := by intro m hm; cases hm
        sep_step -- _m := stepP(progPtr, cap, buf)
        rw [← Function.iterate_succ_apply' (stepMachine code cap) step (initMState x)]
      · wr_set fin := (stepMachine code cap)^[cap] (initMState x)
        have hfinB := hiter_B cap
        have hfin_split : mStateAssn buf cap fin =
            Assn.list buf [fin.1, fin.2.1, fin.2.2.length] *
            Assn.list (buf + 3) (flattenFrames fin.2.2) *
            Assn.block (buf + 3 + 5 * fin.2.2.length) (5 * (cap - fin.2.2.length)) := by
          unfold mStateAssn; rw [pure_mul_of_true hfinB.2.2.1]
        sep_apply hfin_split.le
        sep_step -- mode := mem[buf]
        simp only [List.getElem_cons_zero] at hmode; subst hmode
        sep_step -- if mode == 2
        · sep_step -- rv := mem[buf + 1]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrv; subst hrv
          have hout : (match runMachine code cap x with | some y => y + 1 | none => 0) = fin.2.1 + 1 := by
            unfold runMachine; dsimp only; rw [ite_eq_left ⟨hcap1, hxle⟩, ite_eq_left hcond_2]
          have hrv_fit : fin.2.1 + 1 < 2 ^ w := by have : fin.2.1 ≤ cap := hfinB.2.1; wr_omega
          sep_apply hfin_split.symm.le
          sep_apply (mStateAssn_le_block buf cap fin)
          sep_run
        · have hout : (match runMachine code cap x with | some y => y + 1 | none => 0) = 0 := by
            unfold runMachine; dsimp only; rw [ite_eq_left ⟨hcap1, hxle⟩, ite_eq_right hcond_2]
          sep_apply hfin_split.symm.le
          sep_apply (mStateAssn_le_block buf cap fin)
          sep_run

/-! ## Section 5: Doubling-cap evaluator (`evalCodeDoubling`) and list emitters -/

/-- Doubling-cap evaluator: finds the first power of two `cap` at which `evalCodeCapped` succeeds,
writes the exact result `f x` at `hp`, and returns the scratch end pointer `hp + 4 + 5 * cap`. -/
wram_def evalCodeDoubling (evalP : ℕ) (progPtr, x, hp) {
  cap := 1
  done := 0
  while done == 0 {
    res := evalP(progPtr, x, cap, hp + 1)
    if res {
      mem[hp] := res - 1
      done := 1
    } else {
      cap := 2 * cap
    }
  }
  return hp + 4 + 5 * cap
}

/-- Space upper bound of `evalCodeDoubling` given minimum cap `mcap`. -/
def evalCodeDoublingSpace (mcap : ℕ) : ℕ :=
  4 + 10 * max 1 mcap

/-- Time upper bound of `evalCodeDoubling` given minimum cap `mcap`. -/
def evalCodeDoublingCost (mcap : ℕ) : ℕ :=
  4 * (2 * max 1 mcap) * (evalStepCost (2 * max 1 mcap) + 120) + 400

private lemma evalStepCost_mono {a b : ℕ} (h : a ≤ b) : evalStepCost a ≤ evalStepCost b := by
  unfold evalStepCost
  have := Nat.size_le_size h
  wr_omega

/-- Specification of `evalCodeDoubling` for a total computable function `f` with code `c`. -/
noncomputable def evalCodeDoublingSpec (w : ℕ) (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) : Spec (ℕ × ℕ) where
  pre := fun (x, r) args => ⨆ (progPtr : ℕ) (hp : ℕ),
    let mcap := minCodeCap c hc x
    let sp := evalCodeDoublingSpace mcap
    ⌜args = [progPtr, x, hp] ∧
      progPtr + (codeArr c).length < 2 ^ w ∧
      hp + sp + r < 2 ^ w ∧
      x < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list progPtr (codeArr c) * Assn.free hp (sp + r) *
    $ (evalCodeDoublingCost mcap : ℤ)
  post := fun (x, r) args v => ⨆ (progPtr : ℕ) (hp : ℕ),
    let mcap := minCodeCap c hc x
    let sp := evalCodeDoublingSpace mcap
    ⌜args = [progPtr, x, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + sp⌝ *
    Assn.list progPtr (codeArr c) * (hp ↦ f x) *
    Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

theorem evalCodeDoubling_meets {w : ℕ} {prog : Program} {f evalP : ℕ}
    (c : Nat.Partrec.Code) {fn : ℕ → ℕ} (hc : ∀ x, c.eval x = Part.some (fn x))
    (hproc : prog.procs[f]? = some (evalCodeDoubling evalP))
    (hEval : Meets w prog evalP (evalCodeCappedSpec w)) :
    Meets w prog f (evalCodeDoublingSpec w c hc) := by
  sep_enter ⟨x, r⟩ with hcodeP hhpP hxP hw8
  wr_set mcap := minCodeCap c hc x
  wr_set K := 2 * max 1 mcap
  wr_set sp := evalCodeDoublingSpace mcap
  have hmcap1 : 1 ≤ mcap := minCodeCap_pos c hc x
  have hK_eq : K = 2 * mcap := by dsimp [K]; wr_omega
  have hsp_eq : sp = 4 + 5 * K := by dsimp [sp, evalCodeDoublingSpace, K]; wr_omega
  have hK_fit : K + 1 < 2 ^ w := by wr_omega
  have hsplit0 : sp + r = 1 + (8 + (sp - 9 + r)) := by wr_omega
  rw [hsplit0]
  sep_apply (Assn.free_add' hp 1 _)
  sep_apply (Assn.free_add' (hp + 1) 8 _)
  sep_apply (Assn.free_le_block (hp + 1) 8)
  have hhp0 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list]
  sep_apply hhp0.le
  sep_step -- cap := 1
  sep_step -- done := 0
  have hES_ge : 320 ≤ evalStepCost K := by unfold evalStepCost; wr_omega
  have hDC_def : evalCodeDoublingCost mcap = 4 * K * (evalStepCost K + 120) + 400 := rfl
  have hDC_init_z : (1 - ((0 : ℕ) : ℤ)) * (2 * (2 * (K : ℤ) - (1 : ℕ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 + 40 ≤
      (evalCodeDoublingCost mcap : ℤ) := by
    have h1 : 2 * (2 * K - 1) ≤ 4 * K := by wr_omega
    have h2 : 2 * (2 * K - 1) * (evalStepCost K + 120) ≤ 4 * K * (evalStepCost K + 120) :=
      Nat.mul_le_mul_right _ h1
    have h3 : 2 * (2 * K - 1) * (evalStepCost K + 120) + 180 ≤ evalCodeDoublingCost mcap := by
      rw [hDC_def]; wr_omega
    have h4 : 1 ≤ 2 * K := by wr_omega
    have h5 : (2 * (2 * (K : ℤ) - (1 : ℕ))) = ((2 * (2 * K - 1) : ℕ) : ℤ) := by wr_omega
    simp only [Nat.cast_zero, sub_zero, one_mul]
    rw [h5]; exact_mod_cast h3
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[progPtr, x, hp, st.1, st.2.1, st.2.2.1],
      1 ≤ st.1 ∧ st.1 ≤ K ∧ (st.2.1 = 0 ∨ st.2.1 = 1) ∧
        (st.2.1 = 1 → st.2.2.2 = fn x),
      (1 - (st.2.1 : ℤ)) * (2 * (2 * (K : ℤ) - (st.1 : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40,
      [Assn.list progPtr (codeArr c),
       hp ↦ st.2.2.2,
       Assn.block (hp + 1) (3 + 5 * st.1),
       Assn.free (hp + 4 + 5 * st.1) (sp - (4 + 5 * st.1) + r)]⟩ : SInv))
    (fun st => (1 - st.2.1) * (K + 1 - st.1) + (1 - st.2.1)) from (1, 0, 0, 0) with ⟨cap, done, res, curVal⟩
  · have hdone0 : done = 0 := by wr_omega
    have hcap_fit : cap + 1 < 2 ^ w := by wr_omega
    have hbuf_fit : (hp + 1) + 3 + 5 * cap < 2 ^ w := by wr_omega
    have hcost_step : evalCodeCappedCost cap ≤ cap * (evalStepCost K + 75) + 120 := by
      unfold evalCodeCappedCost
      have h1 := evalStepCost_mono hinv_1
      exact Nat.add_le_add_right (Nat.mul_le_mul_left cap (by wr_omega)) 120
    have hV_c : CodeProgValid (codeArr c) := codeArr_valid c
    sep_step -- res := evalP(progPtr, x, cap, hp + 1)
    sep_step -- if res
    · have hrun_some : runMachine (codeArr c) cap x = some (fn x) := by
        cases h : runMachine (codeArr c) cap x with
        | none => rw [h] at hres_1; exact absurd hres_1 hcond_1
        | some y => exact congrArg some (runMachine_sound hc h)
      have hres_eq : res_1 = fn x + 1 := by rw [hres_1, hrun_some]
      have hfn_fit : fn x < 2 ^ w := by
        have hfinB : MStateBounded ((codeArr c).length / 3) cap
            ((stepMachine (codeArr c) cap)^[cap] (initMState x)) := by
          have hinitB : MStateBounded ((codeArr c).length / 3) cap (initMState x) := by
            have hxle : x ≤ cap := by
              unfold runMachine at hrun_some; split_ifs at hrun_some with h1; exact h1.2
            unfold MStateBounded initMState; dsimp only
            refine ⟨by wr_omega, by wr_omega, by simp; wr_omega, fun fr hfr => ?_⟩
            simp only [List.mem_singleton] at hfr; subst hfr; dsimp only
            exact ⟨(codeArr_valid c).2.1, by wr_omega, hxle, by wr_omega, by wr_omega⟩
          have : ∀ k, MStateBounded ((codeArr c).length / 3) cap
              ((stepMachine (codeArr c) cap)^[k] (initMState x)) := fun k => by
            induction k with
            | zero => exact hinitB
            | succ j ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded (codeArr_valid c) ih
          exact this cap
        have hyle : fn x ≤ cap := by
          unfold runMachine at hrun_some
          dsimp only at hrun_some
          split_ifs at hrun_some with h1 h2
          simp only [Option.some.injEq] at hrun_some
          rw [← hrun_some]; exact hfinB.2.1
        wr_omega
      sep_step -- mem[hp] := res - 1
      rw [show res_1 - 1 = fn x by wr_omega]
      have hzero_done : (1 - ((1 : ℕ) : ℤ)) *
          (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) = 0 := by simp
      have hcred_done_z : (evalCodeCappedCost cap : ℤ) + 100 ≤
          (1 - (done : ℤ)) * (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 - 40 := by
        have h1 : cap * (evalStepCost K + 75) ≤ cap * (evalStepCost K + 120) :=
          Nat.mul_le_mul_left cap (by wr_omega)
        have h3 : (cap + 1) * (evalStepCost K + 120) ≤ 2 * (2 * K - cap) * (evalStepCost K + 120) :=
          Nat.mul_le_mul_right _ (by wr_omega)
        have h4 : evalCodeCappedCost cap ≤ 2 * (2 * K - cap) * (evalStepCost K + 120) :=
          calc evalCodeCappedCost cap
              ≤ cap * (evalStepCost K + 75) + 120 := hcost_step
            _ ≤ cap * (evalStepCost K + 120) + (evalStepCost K + 120) := Nat.add_le_add h1 (by wr_omega)
            _ = (cap + 1) * (evalStepCost K + 120) := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 2 * (2 * K - cap) * (evalStepCost K + 120) := h3
        have h5 : 2 * (2 * (K : ℤ) - (cap : ℤ)) = ((2 * (2 * K - cap) : ℕ) : ℤ) := by wr_omega
        rw [hdone0]; simp only [Nat.cast_zero, sub_zero, one_mul, add_sub_cancel_right]
        rw [h5]; exact_mod_cast (Nat.add_le_add_right h4 100)
      sep_step -- done := 1
    · have hrun_none : runMachine (codeArr c) cap x = none := by
        cases h : runMachine (codeArr c) cap x with
        | none => rfl
        | some y => rw [h] at hres_1; simp only at hres_1; wr_omega
      have hcap_lt : cap < mcap := (runMachine_eq_none_iff c hc cap x).mp hrun_none
      have h2cap_le : 2 * cap ≤ K := by wr_omega
      have hgrow : sp - (4 + 5 * cap) + r = 5 * cap + (sp - (4 + 5 * (2 * cap)) + r) := by wr_omega
      rw [hgrow]
      sep_apply (Assn.free_add' (hp + 4 + 5 * cap) (5 * cap) _)
      sep_apply (Assn.free_le_block (hp + 4 + 5 * cap) (5 * cap))
      have hcomb : Assn.block (hp + 1) (3 + 5 * cap) * Assn.block (hp + 4 + 5 * cap) (5 * cap) =
          Assn.block (hp + 1) (3 + 5 * (2 * cap)) := by
        rw [show hp + 4 + 5 * cap = (hp + 1) + (3 + 5 * cap) by wr_omega, ← Assn.block_add,
          show 3 + 5 * cap + 5 * cap = 3 + 5 * (2 * cap) by wr_omega]
      sep_apply hcomb.le
      have hcred_ok_z :
          (1 - (done : ℤ)) * (2 * (2 * (K : ℤ) - (2 * cap : ℕ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 +
          (evalCodeCappedCost cap : ℤ) + 60 ≤
          (1 - (done : ℤ)) * (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 := by
        have h1 : 2 * (2 * K - cap) = 2 * (2 * K - 2 * cap) + 2 * cap := by wr_omega
        have h2 : cap * (evalStepCost K + 75) ≤ cap * (evalStepCost K + 120) :=
          Nat.mul_le_mul_left cap (by wr_omega)
        have h3 : 180 ≤ cap * (evalStepCost K + 120) :=
          le_trans (by wr_omega : 180 ≤ 1 * (evalStepCost K + 120)) (Nat.mul_le_mul_right _ hinv)
        have hstep : evalCodeCappedCost cap + 60 ≤ 2 * cap * (evalStepCost K + 120) :=
          calc evalCodeCappedCost cap + 60
              ≤ (cap * (evalStepCost K + 75) + 120) + 60 := Nat.add_le_add_right hcost_step 60
            _ = cap * (evalStepCost K + 75) + 180 := by wr_omega
            _ ≤ cap * (evalStepCost K + 120) + cap * (evalStepCost K + 120) := Nat.add_le_add h2 h3
            _ = 2 * cap * (evalStepCost K + 120) := by ring
        have hnat : 2 * (2 * K - 2 * cap) * (evalStepCost K + 120) + 100 +
            evalCodeCappedCost cap + 60 ≤
            2 * (2 * K - cap) * (evalStepCost K + 120) + 100 := by
          rw [h1, Nat.add_mul]; wr_omega
        have h5 : 2 * (2 * (K : ℤ) - (cap : ℤ)) = ((2 * (2 * K - cap) : ℕ) : ℤ) := by wr_omega
        have h6 : 2 * (2 * (K : ℤ) - (2 * cap : ℕ)) = ((2 * (2 * K - 2 * cap) : ℕ) : ℤ) := by wr_omega
        rw [hdone0]; simp only [Nat.cast_zero, sub_zero, one_mul]
        rw [h5, h6]
        have hz : ((2 * (2 * K - 2 * cap) : ℕ) : ℤ) * ((evalStepCost K : ℤ) + 120) + 100 +
            (evalCodeCappedCost cap : ℤ) + 60 ≤
            ((2 * (2 * K - cap) : ℕ) : ℤ) * ((evalStepCost K : ℤ) + 120) + 100 := by
          exact_mod_cast hnat
        wr_omega
      sep_step -- cap := 2 * cap
  · have hdone1 : done = 1 := by wr_omega
    have hcur_eq : curVal = fn x := hinv_3 hdone1
    have hsp_end : hp + 4 + 5 * cap ≤ hp + evalCodeDoublingSpace (minCodeCap c hc x) := by
      change hp + 4 + 5 * cap ≤ hp + sp; wr_omega
    rw [hcur_eq, show sp - (4 + 5 * cap) + r = r + (sp - (4 + 5 * cap)) by wr_omega]
    sep_apply (Assn.free_add' (hp + 4 + 5 * cap) r (sp - (4 + 5 * cap)))
    rw [show 3 + 5 * cap = (hp + 4 + 5 * cap) - (hp + 1) by wr_omega]
    sep_run

/-- Capped list emitter: given length code `lenP` and word code `wordP`, tries to emit
`fList x` at `outBuf` under cap `cap` using scratch `buf` (`3 + 5 * cap` words).
Returns `(fList x).length + 1` on success, or `0` on failure. -/
wram_def emitCodeListCapped (pairCapP evalP : ℕ) (lenProgPtr, wordProgPtr, x, cap, outBuf, buf) {
  lRes := evalP(lenProgPtr, x, cap, buf)
  if lRes == 0 {
    return 0
  } else {
    L := lRes - 1
    if cap < L {
      return 0
    } else {
      i := 0
      while i < L {
        xi := pairCapP(x, i, cap)
        if xi == 0 {
          return 0
        } else {
          wRes := evalP(wordProgPtr, xi - 1, cap, buf)
          if wRes == 0 {
            return 0
          } else {
            mem[outBuf + i] := wRes - 1
            i := i + 1
          }
        }
      }
      return L + 1
    }
  }
}

/-- Combined minimum cap required for `emitCodeListCapped` to emit `fList x`. -/
noncomputable def minListCap
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  let L := (fList x).length
  let maxWordCap := ((List.range L).map fun i =>
    max (Nat.pair x i) (minCodeCap cWord hWord (Nat.pair x i))).foldl max 0
  max (max (minCodeCap cLen hLen x) L) maxWordCap

/-- Time bound of `emitCodeListCapped` at parameter `x` and cap `cap`. -/
def emitCodeListCappedCost (L cap : ℕ) : ℕ :=
  (L + 1) * (evalCodeCappedCost cap + 160) + 120

/-- Specification of `emitCodeListCapped`: returns `(fList x).length + 1` iff `minListCap ≤ cap`,
and on success `outBuf[0..L-1]` holds `fList x`. -/
noncomputable def emitCodeListCappedSpec (w : ℕ)
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) :
    Spec (ℕ × ℕ) where
  pre := fun (x, cap) args => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (outBuf : ℕ) (buf : ℕ),
    ⌜args = [lenPtr, wordPtr, x, cap, outBuf, buf] ∧
      lenPtr + (codeArr cLen).length < 2 ^ w ∧
      wordPtr + (codeArr cWord).length < 2 ^ w ∧
      outBuf + cap < 2 ^ w ∧
      buf + 3 + 5 * cap < 2 ^ w ∧
      x < 2 ^ w ∧ cap + 1 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list lenPtr (codeArr cLen) *
    Assn.list wordPtr (codeArr cWord) *
    Assn.block outBuf cap *
    Assn.block buf (3 + 5 * cap) *
    $ (emitCodeListCappedCost (fList x).length cap : ℤ)
  post := fun (x, cap) args v => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (outBuf : ℕ) (buf : ℕ),
    let ok := minListCap cLen cWord hLen hWord x ≤ cap
    let L := (fList x).length
    ⌜args = [lenPtr, wordPtr, x, cap, outBuf, buf] ∧
      v = if ok then L + 1 else 0⌝ *
    Assn.list lenPtr (codeArr cLen) *
    Assn.list wordPtr (codeArr cWord) *
    (if ok then Assn.list outBuf (fList x) * Assn.block (outBuf + L) (cap - L)
     else Assn.block outBuf cap) *
    Assn.block buf (3 + 5 * cap)

private lemma foldl_max_le_iff (l : List ℕ) (a b : ℕ) :
    l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ y ∈ l, y ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma block_split_head {a n : ℕ} (h : 0 < n) :
    Assn.block a n = (⨆ (v : ℕ), (a ↦ v)) * Assn.block (a + 1) (n - 1) := by
  conv_lhs => rw [show n = 1 + (n - 1) by wr_omega, Assn.block_add]
  congr 1
  unfold Assn.block
  apply le_antisymm
  · refine iSup_le fun xs => Assn.pure_mul_le.mpr fun hlen => ?_
    match xs, hlen with
    | [v], _ => simp only [Assn.list, mul_one]; exact le_iSup (fun v : ℕ => a ↦ v) v
  · refine iSup_le fun v => ?_
    refine (pure_mul_of_true (by rfl : ([v] : List ℕ).length = 1)).symm.le.trans ?_
    simpa [Assn.list] using le_iSup (fun xs : List ℕ => ⌜xs.length = 1⌝ * Assn.list a xs) [v]

theorem emitCodeListCapped_meets {w : ℕ} {prog : Program} {f pairCapP evalP : ℕ}
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (hp : prog.procs[f]? = some (emitCodeListCapped pairCapP evalP))
    (hPair : Meets w prog pairCapP (wramPairCappedSpec w))
    (hEval : Meets w prog evalP (evalCodeCappedSpec w)) :
    Meets w prog f (emitCodeListCappedSpec w cLen cWord hLen hWord) := by
  sep_enter ⟨x, cap⟩ with hlenP hwordP houtP hbufP hxP hcapP hw8
  wr_set L := (fList x).length
  wr_set mcap := minListCap cLen cWord hLen hWord x
  have hEL_z : ((L : ℤ) - (0 : ℕ)) * ((evalCodeCappedCost cap : ℤ) + 160) +
      (evalCodeCappedCost cap : ℤ) + 280 = (emitCodeListCappedCost L cap : ℤ) := by
    unfold emitCodeListCappedCost; push_cast; ring
  have hEL_ge : evalCodeCappedCost cap + 280 ≤ emitCodeListCappedCost L cap := by
    unfold emitCodeListCappedCost; rw [Nat.add_mul, Nat.one_mul]; wr_omega
  have hmcap_iff : minListCap cLen cWord hLen hWord x ≤ cap ↔
      minCodeCap cLen hLen x ≤ cap ∧ L ≤ cap ∧
      ∀ i < L, Nat.pair x i ≤ cap ∧ minCodeCap cWord hWord (Nat.pair x i) ≤ cap := by
    simp only [minListCap, L, max_le_iff, foldl_max_le_iff, Nat.zero_le, true_and,
      List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hV_len : CodeProgValid (codeArr cLen) := codeArr_valid cLen
  have hV_word : CodeProgValid (codeArr cWord) := codeArr_valid cWord
  sep_step -- lRes := evalP(lenProgPtr, x, cap, buf)
  sep_step -- if lRes == 0
  · have hnone : runMachine (codeArr cLen) cap x = none := by
      cases h : runMachine (codeArr cLen) cap x with
      | none => rfl
      | some y => rw [h] at hlRes; simp only at hlRes; wr_omega
    have hlt := (runMachine_eq_none_iff cLen hLen cap x).mp hnone
    have hnot : ¬ minListCap cLen cWord hLen hWord x ≤ cap := fun h => by
      have := (hmcap_iff.mp h).1; wr_omega
    have hout : (if minListCap cLen cWord hLen hWord x ≤ cap then (fList x).length + 1 else 0) = 0 :=
      ite_eq_right hnot
    sep_run
    rw [ite_eq_right hnot]; sep_entail
  · have hsome : runMachine (codeArr cLen) cap x = some L := by
      cases h : runMachine (codeArr cLen) cap x with
      | none => rw [h] at hlRes; exact absurd hlRes hcond
      | some y => exact congrArg some (runMachine_sound hLen h)
    have hlRes_eq : lRes = L + 1 := by rw [hlRes, hsome]
    have hlenCap : minCodeCap cLen hLen x ≤ cap := (runMachine_eq_some_iff cLen hLen cap x).mp hsome
    sep_step -- L := lRes - 1
    rw [show lRes - 1 = L by wr_omega]
    sep_step -- if cap < L
    · have hnot : ¬ minListCap cLen cWord hLen hWord x ≤ cap := fun h => by
        have := (hmcap_iff.mp h).2.1; wr_omega
      have hout : (if minListCap cLen cWord hLen hWord x ≤ cap then (fList x).length + 1 else 0) = 0 :=
        ite_eq_right hnot
      sep_run
      rw [ite_eq_right hnot]; sep_entail
    · have hL_le : L ≤ cap := by wr_omega
      have hx_le : x ≤ cap := by
        unfold runMachine at hsome; split_ifs at hsome with h1; exact h1.2
      sep_step -- i := 0
      sep_apply (show Assn.block outBuf cap ≤
          Assn.list outBuf ((fList x).take 0) * Assn.block (outBuf + 0) (cap - 0) by
        simp)
      sep_while (fun st : ℕ × ℕ × ℕ =>
        (⟨[lenPtr, wordPtr, x, cap, outBuf, buf, lRes, L, st.1, st.2.1, st.2.2],
          st.1 ≤ L ∧ ∀ j < st.1, Nat.pair x j ≤ cap ∧ minCodeCap cWord hWord (Nat.pair x j) ≤ cap,
          (L - st.1) * (evalCodeCappedCost cap + 160) + 50,
          [Assn.list lenPtr (codeArr cLen),
           Assn.list wordPtr (codeArr cWord),
           Assn.list outBuf ((fList x).take st.1),
           Assn.block (outBuf + st.1) (cap - st.1),
           Assn.block buf (3 + 5 * cap)]⟩ : SInv))
        (fun st => L - st.1) from (0, 0, 0) with ⟨i, xi_t, wRes_t⟩
      · have hi_lt : i < L := hcond_2
        have hstep_cred : (evalCodeCappedCost cap : ℤ) + 160 ≤
            ((L : ℤ) - (i : ℤ)) * ((evalCodeCappedCost cap : ℤ) + 160) := by
          have h1 : (1 : ℤ) ≤ (L : ℤ) - (i : ℤ) := by wr_omega
          simpa using mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ (evalCodeCappedCost cap : ℤ) + 160)
        have hlen_take : ((fList x).take i).length = i := List.length_take_of_le (by wr_omega)
        sep_step -- xi := pairCapP(x, i, cap)
        sep_step -- if xi == 0
        · have hpgt : ¬ Nat.pair x i ≤ cap := by
            intro h; rw [ite_eq_left h] at hxi; wr_omega
          have hnot : ¬ minListCap cLen cWord hLen hWord x ≤ cap := fun h =>
            hpgt ((hmcap_iff.mp h).2.2 i hi_lt).1
          have hout : (if minListCap cLen cWord hLen hWord x ≤ cap then (fList x).length + 1 else 0) = 0 :=
            ite_eq_right hnot
          have hrecomb : Assn.list outBuf ((fList x).take i) * Assn.block (outBuf + i) (cap - i) ≤
              Assn.block outBuf cap := by
            calc Assn.list outBuf ((fList x).take i) * Assn.block (outBuf + i) (cap - i)
                ≤ Assn.block outBuf i * Assn.block (outBuf + i) (cap - i) :=
                  Assn.mul_le_mul_of_le (Assn.list_le_block hlen_take) le_rfl
              _ = Assn.block outBuf cap := by
                  rw [← Assn.block_add, show i + (cap - i) = cap by wr_omega]
          sep_apply hrecomb
          sep_run
          rw [ite_eq_right hnot]
          sep_entail
        · have hple : Nat.pair x i ≤ cap := by
            by_contra h; rw [ite_eq_right h] at hxi; exact hcond_3 hxi
          have hxi_eq : xi = Nat.pair x i + 1 := hxi.trans (ite_eq_left hple)
          sep_step -- wRes := evalP(wordProgPtr, xi - 1, cap, buf)
          sep_step -- if wRes == 0
          · have hnone : runMachine (codeArr cWord) cap (Nat.pair x i) = none := by
              rw [show xi - 1 = Nat.pair x i by wr_omega] at hwRes
              cases h : runMachine (codeArr cWord) cap (Nat.pair x i) with
              | none => rfl
              | some y => rw [h] at hwRes; simp only at hwRes; wr_omega
            have hlt := (runMachine_eq_none_iff cWord hWord cap (Nat.pair x i)).mp hnone
            have hnot : ¬ minListCap cLen cWord hLen hWord x ≤ cap := fun h => by
              have := ((hmcap_iff.mp h).2.2 i hi_lt).2; wr_omega
            have hout : (if minListCap cLen cWord hLen hWord x ≤ cap then (fList x).length + 1 else 0) = 0 :=
              ite_eq_right hnot
            have hrecomb : Assn.list outBuf ((fList x).take i) * Assn.block (outBuf + i) (cap - i) ≤
                Assn.block outBuf cap := by
              calc Assn.list outBuf ((fList x).take i) * Assn.block (outBuf + i) (cap - i)
                  ≤ Assn.block outBuf i * Assn.block (outBuf + i) (cap - i) :=
                    Assn.mul_le_mul_of_le (Assn.list_le_block hlen_take) le_rfl
                _ = Assn.block outBuf cap := by
                    rw [← Assn.block_add, show i + (cap - i) = cap by wr_omega]
            sep_apply hrecomb
            sep_run
            rw [ite_eq_right hnot]
            sep_entail
          · have hsomeW : runMachine (codeArr cWord) cap (Nat.pair x i) =
                some ((fList x).getD i 0) := by
              rw [show xi - 1 = Nat.pair x i by wr_omega] at hwRes
              cases h : runMachine (codeArr cWord) cap (Nat.pair x i) with
              | none => rw [h] at hwRes; exact absurd hwRes hcond_4
              | some y =>
                exact congrArg some (by have hy := runMachine_sound hWord h; rwa [Nat.unpair_pair] at hy)
            have hwRes_eq : wRes = (fList x).getD i 0 + 1 := by
              rw [show xi - 1 = Nat.pair x i by wr_omega] at hwRes
              rw [hwRes, hsomeW]
            have hwordCap : minCodeCap cWord hWord (Nat.pair x i) ≤ cap :=
              (runMachine_eq_some_iff cWord hWord cap (Nat.pair x i)).mp (by
                simpa [Nat.unpair_pair] using hsomeW)
            have hw_lt : (fList x).getD i 0 < 2 ^ w := by
              -- Bounded by `cap` from `stepMachine_bounded`
              have hfinB : MStateBounded ((codeArr cWord).length / 3) cap
                  ((stepMachine (codeArr cWord) cap)^[cap] (initMState (Nat.pair x i))) := by
                have hinitB : MStateBounded ((codeArr cWord).length / 3) cap (initMState (Nat.pair x i)) := by
                  unfold MStateBounded initMState; dsimp only
                  refine ⟨by wr_omega, by wr_omega, by simp; wr_omega, fun fr hfr => ?_⟩
                  simp only [List.mem_singleton] at hfr; subst hfr; dsimp only
                  exact ⟨(codeArr_valid cWord).2.1, by wr_omega, hple, by wr_omega, by wr_omega⟩
                have : ∀ k, MStateBounded ((codeArr cWord).length / 3) cap
                    ((stepMachine (codeArr cWord) cap)^[k] (initMState (Nat.pair x i))) := fun k => by
                  induction k with
                  | zero => exact hinitB
                  | succ j ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded (codeArr_valid cWord) ih
                exact this cap
              unfold runMachine at hsomeW
              dsimp only at hsomeW
              split_ifs at hsomeW with h1 h2
              simp only [Option.some.injEq] at hsomeW
              have := hfinB.2.1; wr_omega
            sep_apply (block_split_head (a := outBuf + i) (n := cap - i) (by wr_omega)).le
            sep_step -- mem[outBuf + i] := wRes - 1
            have htake_succ : (fList x).take (i + 1) = (fList x).take i ++ [(fList x).getD i 0] := by
              rw [List.take_succ_eq_append_getElem hi_lt, List.getD_eq_getElem _ 0 hi_lt]
            have hcomb : Assn.list outBuf ((fList x).take i) * ((outBuf + i) ↦ (wRes - 1)) =
                Assn.list outBuf ((fList x).take (i + 1)) := by
              rw [htake_succ, Assn.list_append, hlen_take, Assn.list_singleton,
                show wRes - 1 = (fList x).getD i 0 by wr_omega]
            sep_apply hcomb.le
            sep_step -- i := i + 1
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · exact hinv_1 j hj'
            · exact ⟨hple, hwordCap⟩
      · have hi_eq : i = L := by wr_omega
        subst hi_eq
        have hok : minListCap cLen cWord hLen hWord x ≤ cap := hmcap_iff.mpr ⟨hlenCap, hL_le, hinv_1⟩
        have hout : (if minListCap cLen cWord hLen hWord x ≤ cap then (fList x).length + 1 else 0) = L + 1 :=
          ite_eq_left hok
        rw [show (fList x).take L = fList x from List.take_length]
        sep_run
        rw [ite_eq_left hok]
        sep_entail

/-- Doubling-cap list emitter: emits `fList x` at `outBuf` using a single reusable scratch buffer
at `hp`, returning `(fList x).length`. -/
wram_def emitCodeListDoubling (pairP dblP : ℕ) (lenProgPtr, wordProgPtr, x, outBuf, hp) {
  _v := dblP(lenProgPtr, x, hp)
  L := mem[hp]
  i := 0
  while i < L {
    xi := pairP(x, i)
    _w := dblP(wordProgPtr, xi, hp)
    mem[outBuf + i] := mem[hp]
    i := i + 1
  }
  return L
}

/-- Scratch space needed by `emitCodeListDoubling` at `x` (reuses `hp` across all `i < L`). -/
noncomputable def emitCodeListDoublingSpace
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  evalCodeDoublingSpace (minListCap cLen cWord hLen hWord x)

/-- Time bound of `emitCodeListDoubling` at `x`. -/
noncomputable def emitCodeListDoublingCost
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  ((fList x).length + 1) * (evalCodeDoublingCost (minListCap cLen cWord hLen hWord x) + 120) + 120

/-- Specification of `emitCodeListDoubling`. -/
noncomputable def emitCodeListDoublingSpec (w : ℕ)
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) :
    Spec (ℕ × ℕ) where
  pre := fun (x, r) args => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (outBuf : ℕ) (hp : ℕ),
    let sp := emitCodeListDoublingSpace cLen cWord hLen hWord x
    let L := (fList x).length
    ⌜args = [lenPtr, wordPtr, x, outBuf, hp] ∧
      lenPtr + (codeArr cLen).length < 2 ^ w ∧
      wordPtr + (codeArr cWord).length < 2 ^ w ∧
      outBuf + L < 2 ^ w ∧
      hp + sp + r < 2 ^ w ∧
      x < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list lenPtr (codeArr cLen) *
    Assn.list wordPtr (codeArr cWord) *
    Assn.block outBuf L *
    Assn.free hp (sp + r) *
    $ (emitCodeListDoublingCost cLen cWord hLen hWord x : ℤ)
  post := fun (x, r) args v => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (outBuf : ℕ) (hp : ℕ),
    let sp := emitCodeListDoublingSpace cLen cWord hLen hWord x
    let L := (fList x).length
    ⌜args = [lenPtr, wordPtr, x, outBuf, hp] ∧ v = L⌝ *
    Assn.list lenPtr (codeArr cLen) *
    Assn.list wordPtr (codeArr cWord) *
    Assn.list outBuf (fList x) *
    Assn.block hp sp *
    Assn.free (hp + sp) r

private lemma evalCodeDoublingSpace_mono {a b : ℕ} (h : a ≤ b) :
    evalCodeDoublingSpace a ≤ evalCodeDoublingSpace b := by
  unfold evalCodeDoublingSpace; wr_omega

private lemma evalCodeDoublingCost_mono {a b : ℕ} (h : a ≤ b) :
    evalCodeDoublingCost a ≤ evalCodeDoublingCost b := by
  unfold evalCodeDoublingCost
  have h1 : 4 * (2 * max 1 a) ≤ 4 * (2 * max 1 b) := by wr_omega
  have h2 : evalStepCost (2 * max 1 a) + 120 ≤ evalStepCost (2 * max 1 b) + 120 :=
    Nat.add_le_add_right (evalStepCost_mono (by wr_omega)) 120
  exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 400

/-- Block-reusable specification of `evalCodeDoubling`: takes `Assn.block hp sp` (allowing the
caller to reuse the same scratch buffer across a loop) and returns `(hp ↦ f x) * Assn.block (hp + 1) (sp - 1)`. -/
noncomputable def evalCodeDoublingBlockSpec (w : ℕ) (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) : Spec ℕ where
  pre := fun x args => ⨆ (progPtr : ℕ) (hp : ℕ),
    let mcap := minCodeCap c hc x
    let sp := evalCodeDoublingSpace mcap
    ⌜args = [progPtr, x, hp] ∧
      progPtr + (codeArr c).length < 2 ^ w ∧
      hp + sp < 2 ^ w ∧
      x < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list progPtr (codeArr c) * Assn.block hp sp *
    $ (evalCodeDoublingCost mcap : ℤ)
  post := fun x args v => ⨆ (progPtr : ℕ) (hp : ℕ),
    let mcap := minCodeCap c hc x
    let sp := evalCodeDoublingSpace mcap
    ⌜args = [progPtr, x, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + sp⌝ *
    Assn.list progPtr (codeArr c) * (hp ↦ f x) *
    Assn.block (hp + 1) (sp - 1)

theorem evalCodeDoubling_meets_block {w : ℕ} {prog : Program} {f evalP : ℕ}
    (c : Nat.Partrec.Code) {fn : ℕ → ℕ} (hc : ∀ x, c.eval x = Part.some (fn x))
    (hproc : prog.procs[f]? = some (evalCodeDoubling evalP))
    (hEval : Meets w prog evalP (evalCodeCappedSpec w)) :
    Meets w prog f (evalCodeDoublingBlockSpec w c hc) := by
  sep_enter x with hcodeP hhpP hxP hw8
  wr_set mcap := minCodeCap c hc x
  wr_set K := 2 * max 1 mcap
  wr_set sp := evalCodeDoublingSpace mcap
  have hmcap1 : 1 ≤ mcap := minCodeCap_pos c hc x
  have hK_eq : K = 2 * mcap := by dsimp [K]; wr_omega
  have hsp_eq : sp = 4 + 5 * K := by dsimp [sp, evalCodeDoublingSpace, K]; wr_omega
  have hK_fit : K + 1 < 2 ^ w := by wr_omega
  have hES_ge : 320 ≤ evalStepCost K := by unfold evalStepCost; wr_omega
  have hDC_def : evalCodeDoublingCost mcap = 4 * K * (evalStepCost K + 120) + 400 := rfl
  have hDC_init_z : (1 - ((0 : ℕ) : ℤ)) * (2 * (2 * (K : ℤ) - (1 : ℕ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 + 40 ≤
      (evalCodeDoublingCost mcap : ℤ) := by
    have h1 : 2 * (2 * K - 1) ≤ 4 * K := by wr_omega
    have h2 : 2 * (2 * K - 1) * (evalStepCost K + 120) ≤ 4 * K * (evalStepCost K + 120) :=
      Nat.mul_le_mul_right _ h1
    have h3 : 2 * (2 * K - 1) * (evalStepCost K + 120) + 180 ≤ evalCodeDoublingCost mcap := by
      rw [hDC_def]; wr_omega
    have h4 : 1 ≤ 2 * K := by wr_omega
    have h5 : (2 * (2 * (K : ℤ) - (1 : ℕ))) = ((2 * (2 * K - 1) : ℕ) : ℤ) := by wr_omega
    simp only [Nat.cast_zero, sub_zero, one_mul]
    rw [h5]; exact_mod_cast h3
  sep_apply (block_split_head (a := hp) (n := sp) (by wr_omega)).le
  have hsp_split : Assn.block (hp + 1) (sp - 1) =
      Assn.block (hp + 1) 8 * Assn.block (hp + 9) (sp - 9) := by
    rw [show hp + 9 = (hp + 1) + 8 by wr_omega, ← Assn.block_add,
      show 8 + (sp - 9) = sp - 1 by wr_omega]
  sep_apply hsp_split.le
  sep_step -- cap := 1
  sep_step -- done := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[progPtr, x, hp, st.1, st.2.1, st.2.2.1],
      1 ≤ st.1 ∧ st.1 ≤ K ∧ (st.2.1 = 0 ∨ st.2.1 = 1) ∧
        (st.2.1 = 1 → st.2.2.2 = fn x),
      (1 - (st.2.1 : ℤ)) * (2 * (2 * (K : ℤ) - (st.1 : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40,
      [Assn.list progPtr (codeArr c),
       hp ↦ st.2.2.2,
       Assn.block (hp + 1) (3 + 5 * st.1),
       Assn.block (hp + 4 + 5 * st.1) (sp - (4 + 5 * st.1))]⟩ : SInv))
    (fun st => (1 - st.2.1) * (K + 1 - st.1) + (1 - st.2.1)) from (1, 0, 0, v) with ⟨cap, done, res, curVal⟩
  · have hdone0 : done = 0 := by wr_omega
    have hcap_fit : cap + 1 < 2 ^ w := by wr_omega
    have hbuf_fit : (hp + 1) + 3 + 5 * cap < 2 ^ w := by wr_omega
    have hcost_step : evalCodeCappedCost cap ≤ cap * (evalStepCost K + 75) + 120 := by
      unfold evalCodeCappedCost
      have h1 := evalStepCost_mono hinv_1
      exact Nat.add_le_add_right (Nat.mul_le_mul_left cap (by wr_omega)) 120
    have hV_c : CodeProgValid (codeArr c) := codeArr_valid c
    sep_step -- res := evalP(progPtr, x, cap, hp + 1)
    sep_step -- if res
    · have hrun_some : runMachine (codeArr c) cap x = some (fn x) := by
        cases h : runMachine (codeArr c) cap x with
        | none => rw [h] at hres_1; exact absurd hres_1 hcond_1
        | some y => exact congrArg some (runMachine_sound hc h)
      have hres_eq : res_1 = fn x + 1 := by rw [hres_1, hrun_some]
      have hfn_fit : fn x < 2 ^ w := by
        have hfinB : MStateBounded ((codeArr c).length / 3) cap
            ((stepMachine (codeArr c) cap)^[cap] (initMState x)) := by
          have hinitB : MStateBounded ((codeArr c).length / 3) cap (initMState x) := by
            have hxle : x ≤ cap := by
              unfold runMachine at hrun_some; split_ifs at hrun_some with h1; exact h1.2
            unfold MStateBounded initMState; dsimp only
            refine ⟨by wr_omega, by wr_omega, by simp; wr_omega, fun fr hfr => ?_⟩
            simp only [List.mem_singleton] at hfr; subst hfr; dsimp only
            exact ⟨(codeArr_valid c).2.1, by wr_omega, hxle, by wr_omega, by wr_omega⟩
          have : ∀ k, MStateBounded ((codeArr c).length / 3) cap
              ((stepMachine (codeArr c) cap)^[k] (initMState x)) := fun k => by
            induction k with
            | zero => exact hinitB
            | succ j ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded (codeArr_valid c) ih
          exact this cap
        have hyle : fn x ≤ cap := by
          unfold runMachine at hrun_some
          dsimp only at hrun_some
          split_ifs at hrun_some with h1 h2
          simp only [Option.some.injEq] at hrun_some
          rw [← hrun_some]; exact hfinB.2.1
        wr_omega
      sep_step -- mem[hp] := res - 1
      rw [show res_1 - 1 = fn x by wr_omega]
      have hzero_done : (1 - ((1 : ℕ) : ℤ)) *
          (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) = 0 := by simp
      have hcred_done_z : (evalCodeCappedCost cap : ℤ) + 100 ≤
          (1 - (done : ℤ)) * (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 - 40 := by
        have h1 : cap * (evalStepCost K + 75) ≤ cap * (evalStepCost K + 120) :=
          Nat.mul_le_mul_left cap (by wr_omega)
        have h3 : (cap + 1) * (evalStepCost K + 120) ≤ 2 * (2 * K - cap) * (evalStepCost K + 120) :=
          Nat.mul_le_mul_right _ (by wr_omega)
        have h4 : evalCodeCappedCost cap ≤ 2 * (2 * K - cap) * (evalStepCost K + 120) :=
          calc evalCodeCappedCost cap
              ≤ cap * (evalStepCost K + 75) + 120 := hcost_step
            _ ≤ cap * (evalStepCost K + 120) + (evalStepCost K + 120) := Nat.add_le_add h1 (by wr_omega)
            _ = (cap + 1) * (evalStepCost K + 120) := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 2 * (2 * K - cap) * (evalStepCost K + 120) := h3
        have h5 : 2 * (2 * (K : ℤ) - (cap : ℤ)) = ((2 * (2 * K - cap) : ℕ) : ℤ) := by wr_omega
        rw [hdone0]; simp only [Nat.cast_zero, sub_zero, one_mul, add_sub_cancel_right]
        rw [h5]; exact_mod_cast (Nat.add_le_add_right h4 100)
      sep_step -- done := 1
    · have hrun_none : runMachine (codeArr c) cap x = none := by
        cases h : runMachine (codeArr c) cap x with
        | none => rfl
        | some y => rw [h] at hres_1; simp only at hres_1; wr_omega
      have hcap_lt : cap < mcap := (runMachine_eq_none_iff c hc cap x).mp hrun_none
      have h2cap_le : 2 * cap ≤ K := by wr_omega
      have hgrow : Assn.block (hp + 4 + 5 * cap) (sp - (4 + 5 * cap)) =
          Assn.block (hp + 4 + 5 * cap) (5 * cap) *
          Assn.block (hp + 4 + 5 * (2 * cap)) (sp - (4 + 5 * (2 * cap))) := by
        rw [show hp + 4 + 5 * (2 * cap) = (hp + 4 + 5 * cap) + 5 * cap by wr_omega,
          ← Assn.block_add,
          show 5 * cap + (sp - (4 + 5 * (2 * cap))) = sp - (4 + 5 * cap) by wr_omega]
      sep_apply hgrow.le
      have hcomb : Assn.block (hp + 1) (3 + 5 * cap) * Assn.block (hp + 4 + 5 * cap) (5 * cap) =
          Assn.block (hp + 1) (3 + 5 * (2 * cap)) := by
        rw [show hp + 4 + 5 * cap = (hp + 1) + (3 + 5 * cap) by wr_omega, ← Assn.block_add,
          show 3 + 5 * cap + 5 * cap = 3 + 5 * (2 * cap) by wr_omega]
      sep_apply hcomb.le
      have hcred_ok_z :
          (1 - (done : ℤ)) * (2 * (2 * (K : ℤ) - (2 * cap : ℕ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 +
          (evalCodeCappedCost cap : ℤ) + 60 ≤
          (1 - (done : ℤ)) * (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 100) + 40 := by
        have h1 : 2 * (2 * K - cap) = 2 * (2 * K - 2 * cap) + 2 * cap := by wr_omega
        have h2 : cap * (evalStepCost K + 75) ≤ cap * (evalStepCost K + 120) :=
          Nat.mul_le_mul_left cap (by wr_omega)
        have h3 : 180 ≤ cap * (evalStepCost K + 120) :=
          le_trans (by wr_omega : 180 ≤ 1 * (evalStepCost K + 120)) (Nat.mul_le_mul_right _ hinv)
        have hstep : evalCodeCappedCost cap + 60 ≤ 2 * cap * (evalStepCost K + 120) :=
          calc evalCodeCappedCost cap + 60
              ≤ (cap * (evalStepCost K + 75) + 120) + 60 := Nat.add_le_add_right hcost_step 60
            _ = cap * (evalStepCost K + 75) + 180 := by wr_omega
            _ ≤ cap * (evalStepCost K + 120) + cap * (evalStepCost K + 120) := Nat.add_le_add h2 h3
            _ = 2 * cap * (evalStepCost K + 120) := by ring
        have hnat : 2 * (2 * K - 2 * cap) * (evalStepCost K + 120) + 100 +
            evalCodeCappedCost cap + 60 ≤
            2 * (2 * K - cap) * (evalStepCost K + 120) + 100 := by
          rw [h1, Nat.add_mul]; wr_omega
        have h5 : 2 * (2 * (K : ℤ) - (cap : ℤ)) = ((2 * (2 * K - cap) : ℕ) : ℤ) := by wr_omega
        have h6 : 2 * (2 * (K : ℤ) - (2 * cap : ℕ)) = ((2 * (2 * K - 2 * cap) : ℕ) : ℤ) := by wr_omega
        rw [hdone0]; simp only [Nat.cast_zero, sub_zero, one_mul]
        rw [h5, h6]
        have hz : ((2 * (2 * K - 2 * cap) : ℕ) : ℤ) * ((evalStepCost K : ℤ) + 120) + 100 +
            (evalCodeCappedCost cap : ℤ) + 60 ≤
            ((2 * (2 * K - cap) : ℕ) : ℤ) * ((evalStepCost K : ℤ) + 120) + 100 := by
          exact_mod_cast hnat
        wr_omega
      sep_step -- cap := 2 * cap
  · have hdone1 : done = 1 := by wr_omega
    have hcur_eq : curVal = fn x := hinv_3 hdone1
    have hsp_end : hp + 4 + 5 * cap ≤ hp + evalCodeDoublingSpace (minCodeCap c hc x) := by
      change hp + 4 + 5 * cap ≤ hp + sp; wr_omega
    rw [hcur_eq]
    have hrecomb : Assn.block (hp + 1) (3 + 5 * cap) *
        Assn.block (hp + 4 + 5 * cap) (sp - (4 + 5 * cap)) = Assn.block (hp + 1) (sp - 1) := by
      rw [show hp + 4 + 5 * cap = (hp + 1) + (3 + 5 * cap) by wr_omega, ← Assn.block_add,
        show 3 + 5 * cap + (sp - (4 + 5 * cap)) = sp - 1 by wr_omega]
    sep_apply hrecomb.le
    sep_run

theorem emitCodeListDoubling_meets {w : ℕ} {prog : Program} {f pairP dblP : ℕ}
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (hproc : prog.procs[f]? = some (emitCodeListDoubling pairP dblP))
    (hPair : Meets w prog pairP (wramPairSpec w))
    (hDblLen : Meets w prog dblP (evalCodeDoublingBlockSpec w cLen hLen))
    (hDblWord : Meets w prog dblP (evalCodeDoublingBlockSpec w cWord hWord)) :
    Meets w prog f (emitCodeListDoublingSpec w cLen cWord hLen hWord) := by
  sep_enter ⟨x, r⟩ with hlenP hwordP houtP hhpP hxP hw8
  wr_set L := (fList x).length
  wr_set mcap := minListCap cLen cWord hLen hWord x
  have hELD_z : ((L : ℤ) - (0 : ℕ)) * ((evalCodeDoublingCost mcap : ℤ) + 120) +
      (evalCodeDoublingCost mcap : ℤ) + 240 =
      (emitCodeListDoublingCost cLen cWord hLen hWord x : ℤ) := by
    unfold emitCodeListDoublingCost; push_cast; ring
  wr_set sp := evalCodeDoublingSpace mcap
  have hsp_def : emitCodeListDoublingSpace cLen cWord hLen hWord x = sp := rfl
  have hsp_ge_mcap : mcap ≤ sp := by dsimp [sp, evalCodeDoublingSpace]; wr_omega
  have hmcap_len : minCodeCap cLen hLen x ≤ mcap := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmcap_L : L ≤ mcap := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmcap_word : ∀ i < L, Nat.pair x i ≤ mcap ∧ minCodeCap cWord hWord (Nat.pair x i) ≤ mcap := by
    intro i hi
    have h1 : max (Nat.pair x i) (minCodeCap cWord hWord (Nat.pair x i)) ≤ mcap := by
      have hfold : ((List.range L).map fun j =>
          max (Nat.pair x j) (minCodeCap cWord hWord (Nat.pair x j))).foldl max 0 ≤ mcap :=
        le_max_right _ _
      exact ((foldl_max_le_iff _ _ _).mp hfold).2 _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1⟩
  have hsp_len : evalCodeDoublingSpace (minCodeCap cLen hLen x) ≤ sp :=
    evalCodeDoublingSpace_mono hmcap_len
  have hcost_len : evalCodeDoublingCost (minCodeCap cLen hLen x) ≤ evalCodeDoublingCost mcap :=
    evalCodeDoublingCost_mono hmcap_len
  sep_apply (Assn.free_add' hp (emitCodeListDoublingSpace cLen cWord hLen hWord x) r)
  sep_apply (Assn.free_le_block hp (emitCodeListDoublingSpace cLen cWord hLen hWord x))
  have hsplit_len : Assn.block hp (emitCodeListDoublingSpace cLen cWord hLen hWord x) =
      Assn.block hp (evalCodeDoublingSpace (minCodeCap cLen hLen x)) *
      Assn.block (hp + evalCodeDoublingSpace (minCodeCap cLen hLen x))
        (sp - evalCodeDoublingSpace (minCodeCap cLen hLen x)) := by
    change Assn.block hp sp = _
    rw [← Assn.block_add,
      show evalCodeDoublingSpace (minCodeCap cLen hLen x) +
        (sp - evalCodeDoublingSpace (minCodeCap cLen hLen x)) = sp by wr_omega]
  sep_apply hsplit_len.le
  have hCallLen := hDblLen
  sep_step -- _v := dblP(lenProgPtr, x, hp)
  have hL_fit : L < 2 ^ w := by
    have : mcap ≤ sp := by dsimp [sp, evalCodeDoublingSpace]; wr_omega
    wr_omega
  sep_step -- L := mem[hp]
  subst hL_1
  have hrecomb_len : (hp ↦ L) *
      Assn.block (hp + 1) (evalCodeDoublingSpace (minCodeCap cLen hLen x) - 1) *
      Assn.block (hp + evalCodeDoublingSpace (minCodeCap cLen hLen x))
        (sp - evalCodeDoublingSpace (minCodeCap cLen hLen x)) ≤ Assn.block hp sp := by
    have h1 : (hp ↦ L) ≤ Assn.block hp 1 := by
      simpa [Assn.list] using Assn.list_le_block (a := hp) (l := [L]) rfl
    have hpos : 1 ≤ evalCodeDoublingSpace (minCodeCap cLen hLen x) := by
      unfold evalCodeDoublingSpace; wr_omega
    calc (hp ↦ L) * Assn.block (hp + 1) (evalCodeDoublingSpace (minCodeCap cLen hLen x) - 1) *
          Assn.block (hp + evalCodeDoublingSpace (minCodeCap cLen hLen x))
            (sp - evalCodeDoublingSpace (minCodeCap cLen hLen x))
        ≤ Assn.block hp 1 * Assn.block (hp + 1) (evalCodeDoublingSpace (minCodeCap cLen hLen x) - 1) *
          Assn.block (hp + evalCodeDoublingSpace (minCodeCap cLen hLen x))
            (sp - evalCodeDoublingSpace (minCodeCap cLen hLen x)) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl
      _ = Assn.block hp (evalCodeDoublingSpace (minCodeCap cLen hLen x)) *
          Assn.block (hp + evalCodeDoublingSpace (minCodeCap cLen hLen x))
            (sp - evalCodeDoublingSpace (minCodeCap cLen hLen x)) := by
          rw [← Assn.block_add, show 1 + (evalCodeDoublingSpace (minCodeCap cLen hLen x) - 1) =
            evalCodeDoublingSpace (minCodeCap cLen hLen x) by wr_omega]
      _ = Assn.block hp sp := hsplit_len.symm
  sep_apply hrecomb_len
  sep_step -- i := 0
  sep_apply (show Assn.block outBuf L ≤
      Assn.list outBuf ((fList x).take 0) * Assn.block (outBuf + 0) (L - 0) by
    simp)
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[lenPtr, wordPtr, x, outBuf, hp, _v, L, st.1, st.2.1, st.2.2],
      st.1 ≤ L,
      (L - st.1) * (evalCodeDoublingCost mcap + 120) + 50,
      [Assn.list lenPtr (codeArr cLen),
       Assn.list wordPtr (codeArr cWord),
       Assn.list outBuf ((fList x).take st.1),
       Assn.block (outBuf + st.1) (L - st.1),
       Assn.block hp sp,
       Assn.free (hp + sp) r]⟩ : SInv))
    (fun st => L - st.1) from (0, 0, 0) with ⟨i, xi_t, w_t⟩
  · have hi_lt : i < L := hcond
    have ⟨hpair_le, hwc_le⟩ := hmcap_word i hi_lt
    have hsp_w : evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) ≤ sp :=
      evalCodeDoublingSpace_mono hwc_le
    have hcost_w : evalCodeDoublingCost (minCodeCap cWord hWord (Nat.pair x i)) ≤ evalCodeDoublingCost mcap :=
      evalCodeDoublingCost_mono hwc_le
    have hpair_fit : Nat.pair x i < 2 ^ w := by
      have : mcap ≤ sp := by dsimp [sp, evalCodeDoublingSpace]; wr_omega
      wr_omega
    have hlen_take : ((fList x).take i).length = i := List.length_take_of_le (by wr_omega)
    sep_step -- xi := pairP(x, i)
    have hsplit_w : Assn.block hp sp =
        Assn.block hp (evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) *
        Assn.block (hp + evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)))
          (sp - evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) := by
      rw [← Assn.block_add,
        show evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) +
          (sp - evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) = sp by wr_omega]
    sep_apply hsplit_w.le
    have hCallWord := hDblWord
    sep_step -- _w := dblP(wordProgPtr, xi, hp)
    have hval_eq : (fList (Nat.pair x i).unpair.1).getD (Nat.pair x i).unpair.2 0 =
        (fList x).getD i 0 := by rw [Nat.unpair_pair]
    rw [hval_eq]
    have hw_fit : (fList x).getD i 0 < 2 ^ w := by
      -- Since `runMachine (codeArr cWord) (minCodeCap ...) (Nat.pair x i) = some ((fList x).getD i 0)`
      have hrun := (runMachine_eq_some_iff cWord hWord (minCodeCap cWord hWord (Nat.pair x i))
        (Nat.pair x i)).mpr le_rfl
      rw [Nat.unpair_pair] at hrun
      have hfinB : MStateBounded ((codeArr cWord).length / 3) (minCodeCap cWord hWord (Nat.pair x i))
          ((stepMachine (codeArr cWord) (minCodeCap cWord hWord (Nat.pair x i)))^[minCodeCap cWord hWord (Nat.pair x i)]
            (initMState (Nat.pair x i))) := by
        have hinitB : MStateBounded ((codeArr cWord).length / 3) (minCodeCap cWord hWord (Nat.pair x i))
            (initMState (Nat.pair x i)) := by
          have hxle : Nat.pair x i ≤ minCodeCap cWord hWord (Nat.pair x i) := by
            unfold runMachine at hrun; split_ifs at hrun with h1; exact h1.2
          have hm1 := minCodeCap_pos cWord hWord (Nat.pair x i)
          unfold MStateBounded initMState; dsimp only
          refine ⟨by wr_omega, by wr_omega, by simp; exact hm1, fun fr hfr => ?_⟩
          simp only [List.mem_singleton] at hfr; subst hfr; dsimp only
          exact ⟨(codeArr_valid cWord).2.1, by wr_omega, hxle, by wr_omega, by wr_omega⟩
        have : ∀ k, MStateBounded ((codeArr cWord).length / 3) (minCodeCap cWord hWord (Nat.pair x i))
            ((stepMachine (codeArr cWord) (minCodeCap cWord hWord (Nat.pair x i)))^[k]
              (initMState (Nat.pair x i))) := fun k => by
          induction k with
          | zero => exact hinitB
          | succ j ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded (codeArr_valid cWord) ih
        exact this _
      unfold runMachine at hrun
      dsimp only at hrun
      split_ifs at hrun with h1 h2
      simp only [Option.some.injEq] at hrun
      have hle1 : (fList x).getD i 0 ≤ minCodeCap cWord hWord (Nat.pair x i) := by
        rw [← hrun]; exact hfinB.2.1
      have : mcap ≤ sp := by dsimp [sp, evalCodeDoublingSpace]; wr_omega
      wr_omega
    sep_apply (block_split_head (a := outBuf + i) (n := L - i) (by wr_omega)).le
    sep_step -- mem[outBuf + i] := mem[hp]
    have hrecomb_w : (hp ↦ (fList x).getD i 0) *
        Assn.block (hp + 1) (evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) - 1) *
        Assn.block (hp + evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)))
          (sp - evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) ≤ Assn.block hp sp := by
      have h1 : (hp ↦ (fList x).getD i 0) ≤ Assn.block hp 1 := by
        simpa [Assn.list] using Assn.list_le_block (a := hp) (l := [(fList x).getD i 0]) rfl
      have hpos : 1 ≤ evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) := by
        unfold evalCodeDoublingSpace; wr_omega
      calc (hp ↦ (fList x).getD i 0) *
            Assn.block (hp + 1) (evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) - 1) *
            Assn.block (hp + evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)))
              (sp - evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)))
          ≤ Assn.block hp 1 *
            Assn.block (hp + 1) (evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) - 1) *
            Assn.block (hp + evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)))
              (sp - evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl
        _ = Assn.block hp (evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) *
            Assn.block (hp + evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)))
              (sp - evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i))) := by
            rw [← Assn.block_add,
              show 1 + (evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) - 1) =
                evalCodeDoublingSpace (minCodeCap cWord hWord (Nat.pair x i)) by wr_omega]
        _ = Assn.block hp sp := hsplit_w.symm
    have htake_succ : (fList x).take (i + 1) = (fList x).take i ++ [(fList x).getD i 0] := by
      rw [List.take_succ_eq_append_getElem hi_lt, List.getD_eq_getElem _ 0 hi_lt]
    have hcomb_out : Assn.list outBuf ((fList x).take i) * ((outBuf + i) ↦ (fList x).getD i 0) =
        Assn.list outBuf ((fList x).take (i + 1)) := by
      rw [htake_succ, Assn.list_append, hlen_take, Assn.list_singleton]
    sep_apply hrecomb_w
    sep_apply hcomb_out.le
    sep_step -- i := i + 1
  · have hi_eq : i = L := by wr_omega
    subst hi_eq
    rw [show (fList x).take L = fList x from List.take_length, Nat.sub_self, Assn.block_zero,
      show sp = emitCodeListDoublingSpace cLen cWord hLen hWord x from rfl]
    sep_run

private lemma maxRange_computable {L : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hL : Computable L) (hg : Computable₂ g) :
    Computable (fun x => ((List.range (L x)).map (g x)).foldl max 0) := by
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := by
    have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
      funext ⟨a, b⟩; exact max_def a b
    rw [Computable₂, heq]
    exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst |>.to_comp
  have hrec : Computable (fun x =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => max ih (g x i)) (L x)) :=
    Computable.nat_rec hL (Computable.const 0)
      (hmax.comp (Computable.snd.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun x => ?_
  suffices ∀ k, Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => max ih (g x i)) k =
      ((List.range k).map (g x)).foldl max 0 from this (L x)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← ih]

/-- `minListCap` is computable whenever `fList` is computable. -/
theorem computable_minListCap
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hf : Computable fList)
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) :
    Computable (minListCap cLen cWord hLen hWord) := by
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := by
    have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
      funext ⟨a, b⟩; exact max_def a b
    rw [Computable₂, heq]
    exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst |>.to_comp
  have hL : Computable (fun x => (fList x).length) := Primrec.list_length.to_comp.comp hf
  have hml := computable_minCodeCap cLen hLen
  have hmw := computable_minCodeCap cWord hWord
  have hpair : Computable₂ Nat.pair :=
    (Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)).to_comp
  have hg : Computable₂ (fun x i => max (Nat.pair x i) (minCodeCap cWord hWord (Nat.pair x i))) :=
    hmax.comp hpair (hmw.comp hpair)
  unfold minListCap
  exact hmax.comp (hmax.comp hml hL) (maxRange_computable hL hg)

/-! ## Section 6: Linkable deterministic module `folioApexCodeEvalMod` -/

/-- Deterministic linkable module exporting the universal capped & doubling `Nat.Partrec.Code`
evaluator and list emitters. -/
public def folioApexCodeEvalMod : Module String :=
  ⟨[("folioApexWramSqrt", fun _ => wramSqrt),
    ("folioApexWramUnpair", fun idx => wramUnpair (idx "folioApexWramSqrt")),
    ("folioApexWramPairCapped", fun _ => wramPairCapped),
    ("folioApexWramPair", fun _ => wramPair),
    ("folioApexEvalStepMode0", fun idx => evalStepMode0 (idx "folioApexWramUnpair")),
    ("folioApexEvalStepMode1", fun idx => evalStepMode1 (idx "folioApexWramPairCapped")),
    ("folioApexEvalCodeStep", fun idx =>
      evalCodeStep (idx "folioApexEvalStepMode0") (idx "folioApexEvalStepMode1")),
    ("folioApexEvalCodeCapped", fun idx => evalCodeCapped (idx "folioApexEvalCodeStep")),
    ("folioApexEvalCodeDoubling", fun idx => evalCodeDoubling (idx "folioApexEvalCodeCapped")),
    ("folioApexEmitCodeListCapped", fun idx =>
      emitCodeListCapped (idx "folioApexWramPairCapped") (idx "folioApexEvalCodeCapped")),
    ("folioApexEmitCodeListDoubling", fun idx =>
      emitCodeListDoubling (idx "folioApexWramPair") (idx "folioApexEvalCodeDoubling"))]⟩

public theorem folioApexCodeEvalMod_noRand : folioApexCodeEvalMod.NoRand := by
  unfold folioApexCodeEvalMod; wram_no_rand

public theorem folioApexCodeEvalMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (h : folioApexCodeEvalMod.Placed prog idx) :
    Meets w prog (idx "folioApexWramPairCapped") (wramPairCappedSpec w) ∧
    Meets w prog (idx "folioApexWramPair") (wramPairSpec w) ∧
    Meets w prog (idx "folioApexEvalCodeCapped") (evalCodeCappedSpec w) ∧
    (∀ (c : Nat.Partrec.Code) (fn : ℕ → ℕ) (hc : ∀ x, c.eval x = Part.some (fn x)),
      Meets w prog (idx "folioApexEvalCodeDoubling") (evalCodeDoublingSpec w c hc) ∧
      Meets w prog (idx "folioApexEvalCodeDoubling") (evalCodeDoublingBlockSpec w c hc)) ∧
    (∀ (cLen cWord : Nat.Partrec.Code) (fList : ℕ → List ℕ)
      (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
      (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)),
      Meets w prog (idx "folioApexEmitCodeListCapped") (emitCodeListCappedSpec w cLen cWord hLen hWord) ∧
      Meets w prog (idx "folioApexEmitCodeListDoubling") (emitCodeListDoublingSpec w cLen cWord hLen hWord)) := by
  have hSqrt := wramSqrt_meets (w := w) (h "folioApexWramSqrt" (fun _ => wramSqrt) (by simp [folioApexCodeEvalMod]))
  have hUnpair := wramUnpair_meets (w := w) (h "folioApexWramUnpair" (fun i => wramUnpair (i "folioApexWramSqrt")) (by simp [folioApexCodeEvalMod])) hSqrt
  have hPairC := wramPairCapped_meets (w := w) (h "folioApexWramPairCapped" (fun _ => wramPairCapped) (by simp [folioApexCodeEvalMod]))
  have hPair := wramPair_meets (w := w) (h "folioApexWramPair" (fun _ => wramPair) (by simp [folioApexCodeEvalMod]))
  have hS0 := evalStepMode0_meets (w := w) (h "folioApexEvalStepMode0" (fun i => evalStepMode0 (i "folioApexWramUnpair")) (by simp [folioApexCodeEvalMod])) hUnpair
  have hS1 := evalStepMode1_meets (w := w) (h "folioApexEvalStepMode1" (fun i => evalStepMode1 (i "folioApexWramPairCapped")) (by simp [folioApexCodeEvalMod])) hPairC
  have hStep := evalCodeStep_meets (w := w) (h "folioApexEvalCodeStep" (fun i => evalCodeStep (i "folioApexEvalStepMode0") (i "folioApexEvalStepMode1")) (by simp [folioApexCodeEvalMod])) hS0 hS1
  have hCap := evalCodeCapped_meets (w := w) (h "folioApexEvalCodeCapped" (fun i => evalCodeCapped (i "folioApexEvalCodeStep")) (by simp [folioApexCodeEvalMod])) hStep
  have hDbl : ∀ (c : Nat.Partrec.Code) (fn : ℕ → ℕ) (hc : ∀ x, c.eval x = Part.some (fn x)),
      Meets w prog (idx "folioApexEvalCodeDoubling") (evalCodeDoublingSpec w c hc) ∧
      Meets w prog (idx "folioApexEvalCodeDoubling") (evalCodeDoublingBlockSpec w c hc) := fun c fn hc =>
    ⟨evalCodeDoubling_meets (w := w) c hc (h "folioApexEvalCodeDoubling" (fun i => evalCodeDoubling (i "folioApexEvalCodeCapped")) (by simp [folioApexCodeEvalMod])) hCap,
     evalCodeDoubling_meets_block (w := w) c hc (h "folioApexEvalCodeDoubling" (fun i => evalCodeDoubling (i "folioApexEvalCodeCapped")) (by simp [folioApexCodeEvalMod])) hCap⟩
  refine ⟨hPairC, hPair, hCap, hDbl, fun cLen cWord fList hLen hWord => ⟨?_, ?_⟩⟩
  · exact emitCodeListCapped_meets (w := w) cLen cWord hLen hWord
      (h "folioApexEmitCodeListCapped" (fun i => emitCodeListCapped (i "folioApexWramPairCapped") (i "folioApexEvalCodeCapped")) (by simp [folioApexCodeEvalMod]))
      hPairC hCap
  · exact emitCodeListDoubling_meets (w := w) cLen cWord hLen hWord
      (h "folioApexEmitCodeListDoubling" (fun i => emitCodeListDoubling (i "folioApexWramPair") (i "folioApexEvalCodeDoubling")) (by simp [folioApexCodeEvalMod]))
      hPair (hDbl cLen _ hLen).2 (hDbl cWord _ hWord).2

end FolioApexCodeEval

end

end MinorDecomp
