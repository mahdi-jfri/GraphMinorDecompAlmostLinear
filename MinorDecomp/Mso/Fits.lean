module

public import MinorDecomp.Mso.Contract
public import WordRAM.Module
import Mathlib.Computability.Primrec.List
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Capped-evaluation threshold tester (`bagQueryFits`) and `tower2` bounds

This file defines the elementary-tower threshold `bagQueryTheta` for `BagQueryContract` and proves
that a single deterministic Word-RAM module `bagQueryFitsMod` tests `bagQueryTheta (k, code) ≤ N`
using overflow-free capped evaluation in space `fitsSpace2 5 k code.length N` and linear (hence
`AlmostLinear`) time `bagQueryFitsTime (k, code) N`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Base-2 tower function and elementary inequalities -/

/-- Base-2 exponential tower: `tower2 0 b = b`, `tower2 (h + 1) b = 2 ^ (tower2 h b)`. -/
def tower2 : ℕ → ℕ → ℕ
  | 0, b => b
  | h + 1, b => 2 ^ tower2 h b

theorem primrec_tower2 : Primrec₂ tower2 := by
  have hpow : Nat.Primrec (Nat.unpaired (· ^ ·)) := Nat.Primrec.pow
  have hstep : Nat.Primrec (fun p => 2 ^ (Nat.unpair (Nat.unpair p).2).2) := by
    have hpair : Nat.Primrec (fun p => Nat.pair 2 (Nat.unpair (Nat.unpair p).2).2) :=
      Nat.Primrec.pair (Nat.Primrec.const 2) (Nat.Primrec.right.comp Nat.Primrec.right)
    exact (hpow.comp hpair).of_eq fun p => by simp [Nat.unpaired]
  have hrec : Nat.Primrec (Nat.unpaired fun b h =>
      Nat.rec b (fun _ acc => 2 ^ acc) h) := by
    refine (Nat.Primrec.prec Nat.Primrec.id hstep).of_eq fun p => ?_
    simp only [Nat.unpaired, id_eq]
    induction (Nat.unpair p).2 with
    | zero => rfl
    | succ h _ => simp only [Nat.unpair_pair]
  have h1 : Primrec (fun p : ℕ × ℕ => tower2 p.2 p.1) := by
    refine ((Primrec.nat_iff.mpr hrec).comp Primrec.encode).of_eq fun ⟨b, h⟩ => ?_
    simp only [Encodable.encode_prod_val, Encodable.encode_nat, Nat.unpaired, Nat.unpair_pair]
    induction h with
    | zero => rfl
    | succ h ih => simp only [tower2, ih]
  exact h1.comp (Primrec.pair Primrec.snd Primrec.fst)

theorem tower2_mono_right {h b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) : tower2 h b₁ ≤ tower2 h b₂ := by
  induction h with
  | zero => exact hb
  | succ h ih => exact Nat.pow_le_pow_right (by wr_omega) ih

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  le_of_lt Nat.lt_two_pow_self

theorem tower2_le_succ (h b : ℕ) : tower2 h b ≤ tower2 (h + 1) b :=
  le_two_pow (tower2 h b)

theorem tower2_mono_left {h₁ h₂ b : ℕ} (hh : h₁ ≤ h₂) : tower2 h₁ b ≤ tower2 h₂ b := by
  induction hh with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (tower2_le_succ _ b)

theorem le_tower2 (h b : ℕ) : b ≤ tower2 h b :=
  tower2_mono_left (Nat.zero_le h)

theorem tower2_pos (h : ℕ) {b : ℕ} (hb : 0 < b) : 0 < tower2 h b :=
  lt_of_lt_of_le hb (le_tower2 h b)

theorem sq_le_two_pow {x : ℕ} (hx : 4 ≤ x) : x * x ≤ 2 ^ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (4 + (k + 1)) * (4 + (k + 1)) ≤ 2 * ((4 + k) * (4 + k)) := by wr_nlinarith
    have h2 : 2 ^ (4 + (k + 1)) = 2 * 2 ^ (4 + k) := by
      rw [show 4 + (k + 1) = (4 + k) + 1 by wr_omega, Nat.pow_succ, Nat.mul_comm]
    wr_omega

theorem pow_four_le_two_pow {x : ℕ} (hx : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (16 + (k + 1)) ^ 4 ≤ 2 * (16 + k) ^ 4 := by
      have hdiff : (16 + (k + 1)) ^ 4 + (k ^ 4 + 60 * k ^ 3 + 1338 * k ^ 2 + 13116 * k + 47551) =
          2 * (16 + k) ^ 4 := by ring
      exact Nat.le_of_add_right_le hdiff.le
    have h2 : 2 ^ (16 + (k + 1)) = 2 * 2 ^ (16 + k) := by
      rw [show 16 + (k + 1) = (16 + k) + 1 by wr_omega, Nat.pow_succ, Nat.mul_comm]
    wr_omega

theorem two_mul_le_two_pow {x : ℕ} (hx : 2 ≤ x) : 2 * x ≤ 2 ^ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2 ^ (2 + (k + 1)) = 2 * 2 ^ (2 + k) := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by wr_omega, Nat.pow_succ, Nat.mul_comm]
    wr_omega

theorem three_pow_le_tower2_two {x : ℕ} (hx : 2 ≤ x) : 3 ^ x ≤ tower2 2 x := by
  have h1 : 3 ^ x ≤ 4 ^ x := Nat.pow_le_pow_left (by wr_omega) x
  have h2 : 4 ^ x = 2 ^ (2 * x) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  rw [h2] at h1
  exact le_trans h1 (Nat.pow_le_pow_right (by wr_omega) (two_mul_le_two_pow hx))

theorem pow_le_tower2_add_two {h b e : ℕ} (hb : 4 ≤ b) (he : e ≤ tower2 h b) :
    (tower2 h b) ^ e ≤ tower2 (h + 2) b := by
  wr_set T := tower2 h b
  have hT : 4 ≤ T := le_trans hb (le_tower2 h b)
  calc T ^ e ≤ (2 ^ T) ^ e := Nat.pow_le_pow_left (le_two_pow T) e
    _ = 2 ^ (T * e) := (Nat.pow_mul 2 T e).symm
    _ ≤ 2 ^ (T * T) := Nat.pow_le_pow_right (by wr_omega) (Nat.mul_le_mul_left T he)
    _ ≤ 2 ^ (2 ^ T) := Nat.pow_le_pow_right (by wr_omega) (sq_le_two_pow hT)
    _ = tower2 (h + 2) b := rfl

/-! ## 2. `BagQuery` threshold function `bagQueryTheta` -/

/-- Tower height for `bagQueryTheta` as a function of `code.length`. -/
def bagQueryHeight (codeLen : ℕ) : ℕ :=
  8 * codeLen + 24

/-- Tower base for `bagQueryTheta` from `(k, code)`. -/
def bagQueryBase (k : ℕ) (code : List ℕ) : ℕ :=
  16 + k + code.length + code.getD 0 0 + code.getD 1 0 + code.getD 4 0 + code.getD 5 0

/-- Computable threshold (and linear-time multiplier) for `BagQueryContract`. -/
def bagQueryTheta (p : ℕ × List ℕ) : ℕ :=
  tower2 (bagQueryHeight p.2.length) (bagQueryBase p.1 p.2)

theorem primrec_bagQueryBase : Primrec (fun p : ℕ × List ℕ => bagQueryBase p.1 p.2) := by
  unfold bagQueryBase
  have hlen : Primrec (fun p : ℕ × List ℕ => p.2.length) := Primrec.list_length.comp Primrec.snd
  have hg0 : Primrec (fun p : ℕ × List ℕ => p.2.getD 0 0) :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)
  have hg1 : Primrec (fun p : ℕ × List ℕ => p.2.getD 1 0) :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 1)
  have hg4 : Primrec (fun p : ℕ × List ℕ => p.2.getD 4 0) :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 4)
  have hg5 : Primrec (fun p : ℕ × List ℕ => p.2.getD 5 0) :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 5)
  have h1 : Primrec (fun p : ℕ × List ℕ => 16 + p.1) :=
    Primrec.nat_add.comp (Primrec.const 16) Primrec.fst
  have h2 := Primrec.nat_add.comp h1 hlen
  have h3 := Primrec.nat_add.comp h2 hg0
  have h4 := Primrec.nat_add.comp h3 hg1
  have h5 := Primrec.nat_add.comp h4 hg4
  exact Primrec.nat_add.comp h5 hg5

theorem computable_bagQueryTheta : Computable bagQueryTheta := by
  have hH : Primrec (fun p : ℕ × List ℕ => bagQueryHeight p.2.length) := by
    unfold bagQueryHeight
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.list_length.comp Primrec.snd))
      (Primrec.const 24)
  exact (primrec_tower2.comp hH primrec_bagQueryBase).to_comp

theorem bagQueryTheta_contract_bound (k : ℕ) (code : List ℕ) (N : ℕ)
    (h : bagQueryTheta (k, code) ≤ N) :
    bagQueryTheta (k, code) * (N + 1) ≤ (N + 2) ^ 2 := by
  wr_nlinarith

/-- Time bound of `bagQueryFits`: linear in `N` with computable coefficient in `(k, code)`. -/
def bagQueryFitsTime (p : ℕ × List ℕ) (N : ℕ) : ℕ :=
  (90 * bagQueryHeight p.2.length + 100) * N + (120 * bagQueryHeight p.2.length + 600)

theorem almostLinear_bagQueryFitsTime : AlmostLinear bagQueryFitsTime := by
  have hH : Computable (fun p : ℕ × List ℕ => bagQueryHeight p.2.length) := by
    unfold bagQueryHeight
    exact (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.list_length.comp Primrec.snd))
      (Primrec.const 24)).to_comp
  have ha : Computable (fun p : ℕ × List ℕ => 90 * bagQueryHeight p.2.length + 100) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 90) hH) (Computable.const 100)
  have hb : Computable (fun p : ℕ × List ℕ => 120 * bagQueryHeight p.2.length + 600) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 120) hH) (Computable.const 600)
  exact AlmostLinear.linear ha hb

/-- Polynomial upper bound on `bagQueryFitsTime`: for all `k`, `code`, and `N`,
`bagQueryFitsTime (k, code) N ≤ fitsSpace2 14 k code.length N`. -/
theorem bagQueryFitsTime_le_fitsSpace2 (k : ℕ) (code : List ℕ) (N : ℕ) :
    bagQueryFitsTime (k, code) N ≤ fitsSpace2 14 k code.length N := by
  unfold bagQueryFitsTime bagQueryHeight fitsSpace2
  dsimp only
  wr_set X := k + code.length + N + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; wr_omega
  have hL : code.length ≤ X := by dsimp only [X]; wr_omega
  have hN : N ≤ X := by dsimp only [X]; wr_omega
  clear_value X
  have h1 : (90 * (8 * code.length + 24) + 100) * N ≤ (720 * X + 2260) * X :=
    Nat.mul_le_mul (by wr_omega) hN
  have h2 : 720 * X + 2260 ≤ 2980 * X := by wr_omega
  have h3 : (720 * X + 2260) * X ≤ 2980 * (X * X) := by
    have := Nat.mul_le_mul_right X h2; wr_nlinarith
  have h4 : 120 * (8 * code.length + 24) + 600 ≤ 4440 * X := by wr_omega
  have h5 : X ≤ X * X := Nat.le_mul_self X
  have h6 : 4440 * X ≤ 4440 * (X * X) := Nat.mul_le_mul_left 4440 h5
  have h7 : 7420 ≤ X ^ 13 :=
    (by decide : 7420 ≤ 2 ^ 13).trans (Nat.pow_le_pow_left hX2 13)
  calc (90 * (8 * code.length + 24) + 100) * N + (120 * (8 * code.length + 24) + 600)
      ≤ 7420 * (X * X) := by wr_omega
    _ ≤ X ^ 13 * (X * X) := Nat.mul_le_mul_right _ h7
    _ = X ^ 15 := by ring

/-! ## 3. Word-RAM capped arithmetic helpers (`cappedAdd`, `cappedPow2`, `readGetD`) -/

/-- Return `min (cur + x) (N + 1)` without overflowing `2 ^ w`, assuming `N + 1 < 2 ^ w`. -/
wram_def cappedAdd (cur, x, N) {
  if N < cur {
    return N + 1
  }
  if N < x {
    return N + 1
  }
  if N - x < cur {
    return N + 1
  } else {
    return cur + x
  }
}

def cappedAddSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (cur, x, N) args =>
    ⌜args = [cur, x, N] ∧ cur < 2 ^ w ∧ x < 2 ^ w ∧ N + 1 < 2 ^ w⌝
  post := fun (cur, x, N) args v =>
    ⌜args = [cur, x, N] ∧ v = min (cur + x) (N + 1)⌝

theorem cappedAdd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cappedAdd) :
    Meets w p f ((cappedAddSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨cur, x, N⟩ with hcur hx hN
  sep_step -- if N < cur
  · sep_run
  · sep_step -- Stmt.nop
    sep_step -- if N < x
    · sep_run
    · sep_step -- Stmt.nop
      sep_step -- if N - x < cur
      · sep_run
      · sep_run

/-- Return `min (2 ^ cur) (N + 1)` without overflowing `2 ^ w`, assuming `cur ≤ N` and
`N + 1 < 2 ^ w`. -/
wram_def cappedPow2 (cur, N) {
  p := 1
  over := 0
  if N < 1 {
    over := 1
  }
  for j in 0 .. cur {
    if over == 0 {
      if N - p < p {
        over := 1
      } else {
        p := p + p
      }
    }
  }
  if over == 1 {
    return N + 1
  } else {
    return p
  }
}

def cappedPow2Spec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (cur, N) args =>
    ⌜args = [cur, N] ∧ cur ≤ N ∧ N + 1 < 2 ^ w⌝
  post := fun (cur, N) args v =>
    ⌜args = [cur, N] ∧ v = min (2 ^ cur) (N + 1)⌝

theorem cappedPow2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cappedPow2) :
    Meets w p f ((cappedPow2Spec w).withCost fun x _ => 70 * x.1 + 60) := by
  sep_enter ⟨cur, N⟩ with hcur hN
  sep_step -- p := 1
  sep_step -- over := 0
  sep_step -- if N < 1
  · sep_step -- over := 1
    have hN0 : N = 0 := by wr_omega
    have hcur0 : cur = 0 := by wr_omega
    subst hN0; subst hcur0
    sep_for (fun j (p0 : ℕ) =>
      ⟨[0, 0, p0, 1, j],
        j ≤ 0 ∧ p0 = 1,
        20,
        []⟩)
      with p0
    · wr_omega
    · sep_run
  · sep_step -- Stmt.nop
    sep_for (fun j (st : ℕ × ℕ) =>
      ⟨[cur, N, st.1, st.2, j],
        j ≤ cur ∧ ((st.2 = 0 ∧ st.1 = 2 ^ j ∧ st.1 ≤ N) ∨ (st.2 = 1 ∧ N < 2 ^ j)),
        50 * (cur - j) + 20,
        []⟩)
      with ⟨p0, ov0⟩
    · rcases hinv_1 with ⟨hov, hp_eq, hp_le⟩ | ⟨hov, hgt⟩
      · subst hov; subst hp_eq
        sep_step -- if over == 0
        sep_step -- if N - p < p
        · have h2p : N < 2 ^ (j + 1) := by rw [Nat.pow_succ]; wr_omega
          sep_run
        · have h2p : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; wr_omega
          sep_run
      · subst hov
        sep_step -- if over == 0
        have h2p : N < 2 ^ (j + 1) := by
          have : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
          wr_omega
        sep_run
    · rcases hinv_1 with ⟨hov, hp_eq, hp_le⟩ | ⟨hov, hgt⟩
      · subst hov; subst hp_eq
        sep_run
      · subst hov
        sep_run

/-- Return `xs.getD idx 0` from `Assn.list arr xs`. -/
wram_def readGetD (arr, len, idx) {
  if idx < len {
    v := mem[arr + idx]
    return v
  } else {
    return 0
  }
}

def readGetDSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, idx) args => ⨆ arr : ℕ,
    ⌜args = [arr, xs.length, idx] ∧ 1 < 2 ^ w ∧ idx < 2 ^ w ∧ arr + xs.length < 2 ^ w⌝ *
    Assn.list arr xs
  post := fun (xs, idx) args v => ⨆ arr : ℕ,
    ⌜args = [arr, xs.length, idx] ∧ v = xs.getD idx 0 ∧ v < 2 ^ w⌝ *
    Assn.list arr xs

theorem readGetD_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readGetD) :
    Meets w p f ((readGetDSpec w).withCost fun _ _ => 25) := by
  sep_enter ⟨xs, idx⟩ with hw1 hidx harr
  sep_words
  sep_step -- if idx < len
  · have hget : xs[idx]'(by wr_omega) = xs.getD idx 0 := (List.getD_eq_getElem xs 0 (by wr_omega)).symm
    have hlt : xs.getD idx 0 < 2 ^ w := hget ▸ hwords_1 _ (List.getElem_mem (by wr_omega))
    sep_step -- v := mem[arr + idx]
    rw [hget] at *
    sep_run
  · have hdef : xs.getD idx 0 = 0 := List.getD_eq_default xs 0 (by wr_omega)
    rw [hdef]
    sep_run

/-! ## 4. Main threshold tester `bagQueryFits` -/

/-- Capped-evaluation threshold tester for `bagQueryTheta`: writes `1` at `h` iff
`bagQueryTheta (k, code) ≤ N` and `0` otherwise, returning `h + 1`. -/
wram_def bagQueryFits (addP powP getP : ℕ) (k, phiAddr, len, N, h) {
  cur := addP(0, 16, N)
  cur := addP(cur, k, N)
  cur := addP(cur, len, N)
  x := getP(phiAddr, len, 0)
  cur := addP(cur, x, N)
  x := getP(phiAddr, len, 1)
  cur := addP(cur, x, N)
  x := getP(phiAddr, len, 4)
  cur := addP(cur, x, N)
  x := getP(phiAddr, len, 5)
  cur := addP(cur, x, N)
  H := 8 * len + 24
  for i in 0 .. H {
    if cur < N + 1 {
      cur := powP(cur, N)
    }
  }
  if cur < N + 1 {
    mem[h] := 1
  } else {
    mem[h] := 0
  }
  return h + 1
}

private theorem min_add_cap (a b N : ℕ) :
    min (min a (N + 1) + b) (N + 1) = min (a + b) (N + 1) := by
  wr_omega

private theorem min_tower2_step (a N : ℕ) :
    (if min a (N + 1) ≤ N then min (2 ^ min a (N + 1)) (N + 1) else min a (N + 1)) =
      min (2 ^ a) (N + 1) := by
  split_ifs with h
  · have ha : a ≤ N := by wr_omega
    rw [min_eq_left (by wr_omega : a ≤ N + 1)]
  · have ha : N + 1 ≤ a := by wr_omega
    rw [min_eq_right ha]
    have h2 : N + 1 ≤ 2 ^ a := le_trans ha (le_two_pow a)
    exact (min_eq_right h2).symm

private theorem fitsSpace2_5_bounds_aux (s len : ℕ) (hs : 2 ≤ s) (hlen : len + 2 ≤ s) :
    64 ≤ s ^ 6 ∧ 8 * len + 24 < s ^ 6 ∧ s ≤ s ^ 6 := by
  have h64 : 64 ≤ s ^ 6 := Nat.pow_le_pow_left hs 6
  have hs6 : 32 * s ≤ s ^ 6 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right s (Nat.pow_le_pow_left hs 5)
  exact ⟨h64, lt_of_lt_of_le (by omega) hs6, le_trans (by omega) hs6⟩

private theorem fitsSpace2_5_bounds (k len N : ℕ) :
    64 ≤ fitsSpace2 5 k len N ∧
    8 * len + 24 < fitsSpace2 5 k len N ∧
    k + len + N + 2 ≤ fitsSpace2 5 k len N :=
  fitsSpace2_5_bounds_aux (k + len + N + 2) len (by omega) (by omega)

theorem bagQueryFits_meets {w : ℕ} {p : Program} {f addP powP getP : ℕ}
    (hp : p.procs[f]? = some (bagQueryFits addP powP getP))
    (hadd : Meets w p addP ((cappedAddSpec w).withCost fun _ _ => 30))
    (hpow : Meets w p powP ((cappedPow2Spec w).withCost fun x _ => 70 * x.1 + 60))
    (hget : Meets w p getP ((readGetDSpec w).withCost fun _ _ => 25)) :
    Meets w p f (bagQueryFitsSpec w bagQueryTheta 5 bagQueryFitsTime) := by
  sep_enter ⟨k, code, N, r⟩ with hphi_w hh_w
  obtain ⟨h64, hH_lt, hs_le⟩ := fitsSpace2_5_bounds k code.length N
  have hN1_w : N + 1 < 2 ^ w := by wr_omega
  have hk_w : k < 2 ^ w := by wr_omega
  have hlen_w : code.length < 2 ^ w := by wr_omega
  have hH_w : 8 * code.length + 24 < 2 ^ w := by wr_omega
  have h64_w : 64 < 2 ^ w := by wr_omega
  wr_set bud := fitsSpace2 5 k code.length N
  dsimp only [bagQueryFitsSpec]
  have htheta_eq : bagQueryTheta (k, code) = tower2 (bagQueryHeight code.length) (bagQueryBase k code) := rfl
  rw [htheta_eq]
  generalize hH_def : bagQueryHeight code.length = H
  generalize hbase_def : bagQueryBase k code = base
  have hH_eq_raw : 8 * code.length + 24 = H := hH_def
  sep_words
  sep_apply (show Assn.free h (bud + r) ≤
      (h ↦ 0) * Assn.free (h + 1) r * Assn.gc by
    have h1 : bud + r = 1 + (r + (bud - 1)) := by wr_omega
    rw [h1, Assn.free_add', Assn.free_add']
    have hpt : Assn.free h 1 = (h ↦ 0) := by simp [Assn.free, Assn.list]
    rw [hpt]
    have hgc : Assn.free (h + 1 + r) (bud - 1) ≤ Assn.gc :=
      le_trans (Assn.free_le_block _ _) (Assn.noDebt_block _ _)
    calc (h ↦ 0) * (Assn.free (h + 1) r * Assn.free (h + 1 + r) (bud - 1))
        = (h ↦ 0) * Assn.free (h + 1) r * Assn.free (h + 1 + r) (bud - 1) := by ac_rfl
      _ ≤ (h ↦ 0) * Assn.free (h + 1) r * Assn.gc := Assn.mul_le_mul_of_le le_rfl hgc)
  sep_step from (0, 16, N) -- cur := addP(0, 16, N)
  try subst cur; rw [Nat.zero_add] at *
  sep_step from (min 16 (N + 1), k, N) -- cur := addP(cur, k, N)
  try subst cur; rw [min_add_cap]
  sep_step from (min (16 + k) (N + 1), code.length, N) -- cur := addP(cur, len, N)
  try subst cur; rw [min_add_cap]
  sep_step from (code, 0) -- x := getP(phiAddr, len, 0)
  sep_step from (min (16 + k + code.length) (N + 1), code.getD 0 0, N) -- addP
  try subst cur; rw [min_add_cap]
  sep_step from (code, 1) -- x := getP(phiAddr, len, 1)
  sep_step from (min (16 + k + code.length + code.getD 0 0) (N + 1), code.getD 1 0, N) -- addP
  try subst cur; rw [min_add_cap]
  sep_step from (code, 4) -- x := getP(phiAddr, len, 4)
  sep_step from (min (16 + k + code.length + code.getD 0 0 + code.getD 1 0) (N + 1), code.getD 4 0, N) -- addP
  try subst cur; rw [min_add_cap]
  sep_step from (code, 5) -- x := getP(phiAddr, len, 5)
  sep_step from (min (16 + k + code.length + code.getD 0 0 + code.getD 1 0 + code.getD 4 0) (N + 1), code.getD 5 0, N) -- addP
  try subst cur; rw [min_add_cap]
  sep_step -- H := 8 * len + 24
  have hH_eq : H_1 = H := by wr_omega
  clear hH_1; subst H_1
  have hcur_base : min (16 + k + code.length + code.getD 0 0 + code.getD 1 0 + code.getD 4 0 + code.getD 5 0) (N + 1) =
      min (tower2 0 base) (N + 1) := by rw [← hbase_def]; rfl
  rw [hcur_base]
  sep_for (fun i (c0 : ℕ) =>
    ⟨[k, phiAddr, code.length, N, h, c0, code.getD 5 0, H, i],
      i ≤ H ∧ c0 = min (tower2 i base) (N + 1),
      (70 * N + 90) * (H - i) + 30,
      [Assn.list phiAddr code, (h ↦ 0), Assn.free (h + 1) r]⟩)
    with c0
  · subst hinv_1
    have hstep_cost : (70 * N + 90) * (H - i) = (70 * N + 90) * (H - (i + 1)) + (70 * N + 90) := by
      rw [show H - i = (H - (i + 1)) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_step -- if cur < N + 1
    · have hle_N : min (tower2 i base) (N + 1) ≤ N := by wr_omega
      sep_step from (min (tower2 i base) (N + 1), N) -- powP
      try subst cur
      have hmin_eq : min (2 ^ min (tower2 i base) (N + 1)) (N + 1) = min (tower2 (i + 1) base) (N + 1) := by
        have h1 := min_tower2_step (tower2 i base) N
        simp only [hle_N, ↓reduceIte] at h1
        exact h1
      rw [hmin_eq]
    · have hgt_N : ¬ min (tower2 i base) (N + 1) ≤ N := by wr_omega
      have hmin_eq : min (tower2 i base) (N + 1) = min (tower2 (i + 1) base) (N + 1) := by
        have h1 := min_tower2_step (tower2 i base) N
        simp only [hgt_N, ↓reduceIte] at h1
        exact h1
      rw [hmin_eq]
      try sep_run
  · subst hinv_1
    sep_step -- if cur < N + 1
    · have hle : tower2 H base ≤ N := by wr_omega
      simp only [hle, ↓reduceIte]
      sep_run
      rw [Nat.sub_self]
      have h0 : (0 : ℤ) ≤ (70 * ↑N + 90) * (↑H - ↑H) + 30 - 14 := by wr_omega
      calc $ ((70 * ↑N + 90) * (↑H - ↑H) + 30 - 14)
          = Assn.list (h + 1) [] * $ ((70 * ↑N + 90) * (↑H - ↑H) + 30 - 14) := by
              simp [Assn.list_nil]
        _ ≤ Assn.block (h + 1) 0 * Assn.gc :=
              Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.credits_le_gc h0)
    · have hgt : ¬ tower2 H base ≤ N := by wr_omega
      simp only [hgt, ↓reduceIte]
      sep_run
      rw [Nat.sub_self]
      have h0 : (0 : ℤ) ≤ (70 * ↑N + 90) * (↑H - ↑H) + 30 - 14 := by wr_omega
      calc $ ((70 * ↑N + 90) * (↑H - ↑H) + 30 - 14)
          = Assn.list (h + 1) [] * $ ((70 * ↑N + 90) * (↑H - ↑H) + 30 - 14) := by
              simp [Assn.list_nil]
        _ ≤ Assn.block (h + 1) 0 * Assn.gc :=
              Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.credits_le_gc h0)
  · unfold bagQueryFitsTime
    rw [hH_def]
    have hnat : (70 * N + 90) * H + 9 * H + 520 ≤ (90 * H + 100) * N + (120 * H + 600) := by
      have h1 : (70 * N + 90) * H = 70 * H * N + 90 * H := by ring
      have h2 : (90 * H + 100) * N = 90 * H * N + 100 * N := by ring
      have h3 : 70 * H * N ≤ 90 * H * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right H (by wr_omega))
      wr_omega
    have hz : (((70 * N + 90) * H + 9 * H + 520 : ℕ) : ℤ) ≤
        (((90 * H + 100) * N + (120 * H + 600) : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hz ⊢
    rw [sub_zero]
    wr_omega

/-! ## 5. Linked deterministic module `bagQueryFitsMod` -/

/-- Deterministic Word-RAM module exporting `"bagQueryFits"` and its capped-arithmetic helpers. -/
def bagQueryFitsMod : Module String :=
  ⟨[("cappedAdd", fun _ => cappedAdd),
    ("cappedPow2", fun _ => cappedPow2),
    ("readGetD", fun _ => readGetD),
    ("bagQueryFits", fun idx =>
      bagQueryFits (idx "cappedAdd") (idx "cappedPow2") (idx "readGetD"))]⟩

theorem bagQueryFitsMod_noRand : bagQueryFitsMod.NoRand := by
  wram_no_rand

theorem bagQueryFits_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : bagQueryFitsMod.Placed p idx) :
    Meets w p (idx "bagQueryFits") (bagQueryFitsSpec w bagQueryTheta 5 bagQueryFitsTime) := by
  have hadd := cappedAdd_meets (w := w)
    (hP.get (n := "cappedAdd") (b := fun _ => cappedAdd) (by first | mem_step | simp [bagQueryFitsMod]))
  have hpow := cappedPow2_meets (w := w)
    (hP.get (n := "cappedPow2") (b := fun _ => cappedPow2) (by first | mem_step | simp [bagQueryFitsMod]))
  have hget := readGetD_meets (w := w)
    (hP.get (n := "readGetD") (b := fun _ => readGetD) (by first | mem_step | simp [bagQueryFitsMod]))
  exact bagQueryFits_meets
    (hP.get (n := "bagQueryFits")
      (b := fun idx => bagQueryFits (idx "cappedAdd") (idx "cappedPow2") (idx "readGetD"))
      (by first | mem_step | simp [bagQueryFitsMod]))
    hadd hpow hget

end MinorDecomp.Mso
