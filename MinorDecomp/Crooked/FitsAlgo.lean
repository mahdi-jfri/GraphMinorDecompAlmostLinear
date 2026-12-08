module

public import MinorDecomp.Crooked.MainMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Threshold Tester `crookedPathsFits` (`thresholdFitsSpec`) for Lemma 12.1
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Section 4: Threshold tester `crookedPathsFits` (`thresholdFitsSpec`) -/

/-- Capped-evaluation threshold tester for `cpThresh θ_RM q = max (cpBaseThresh q) (θ_RM (4q - 4, 0))`:
checks `1000000 * (q + 1)^8 * (2q)! ≤ N` via overflow-free division-guarded multiplication,
and only if that holds delegates to `rmFitsP(4q - 4, 0, N, hp)`. -/
wram_def crookedPathsFits (rmFitsP : ℕ) (q, N, hp) {
  if N < 1000000 {
    mem[hp] := 0
    return hp + 1
  } else {
    ok := 1
    acc := 1000000
    q1 := q + 1
    for i in 0 .. 8 {
      if ok == 1 {
        qDiv := N / q1
        if qDiv < acc {
          ok := 0
        } else {
          acc := acc * q1
        }
      } else {
        skip
      }
    }
    limJ := q + q + 1
    for j in 1 .. limJ {
      if ok == 1 {
        qDiv := N / j
        if qDiv < acc {
          ok := 0
        } else {
          acc := acc * j
        }
      } else {
        skip
      }
    }
    if ok == 0 {
      mem[hp] := 0
      return hp + 1
    } else {
      if q < 2 {
        v := rmFitsP(0, 0, N, hp)
        return v
      } else {
        v := rmFitsP(q + q + q + q - 4, 0, N, hp)
        return v
      }
    }
  }
}

/-- Time bound of `crookedPathsFits` (almost linear in `(q, N)`). -/
def cpFitsCost (T_f_RM : ℕ × ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  250 * q + T_f_RM (4 * q - 4, 0) N + 1000

theorem almostLinear_cpFitsCost {T_f_RM : ℕ × ℕ → ℕ → ℕ} (hTf : AlmostLinear T_f_RM) :
    AlmostLinear (cpFitsCost T_f_RM) := by
  have h1 : AlmostLinear (fun q (_ : ℕ) => 250 * q + 1000) :=
    AlmostLinear.of_computable_const
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 250) Computable.id)
        (Computable.const 1000))
  have h2 : AlmostLinear (fun q N => T_f_RM (4 * q - 4, 0) N) :=
    AlmostLinear.comp_param
      (Computable.pair
        (Primrec.nat_sub.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id)
          (Computable.const 4))
        (Computable.const 0)) hTf
  exact AlmostLinear.of_le (fun q N => by unfold cpFitsCost; wr_omega) (AlmostLinear.add h1 h2)

/-- Capped-product helper: `a * b ≤ lim ↔ a ≤ lim / b` for `0 < b`. -/
private theorem mul_le_iff_le_div {a b lim : ℕ} (hb : 0 < b) : a * b ≤ lim ↔ a ≤ lim / b :=
  (Nat.le_div_iff_mul_le hb).symm

/-- Space exponent `3 * dFits_RM + 22` satisfies `fitsSpace2 dFits_RM (4q - 4) 0 N ≤ fitsSpace _ q N`
and `1000000 < fitsSpace _ q N`. -/
private theorem fitsSpace2_le_cpFitsSpace (dFits_RM q N : ℕ) :
    fitsSpace2 dFits_RM (4 * q - 4) 0 N ≤ fitsSpace (3 * dFits_RM + 22) q N := by
  unfold fitsSpace2 fitsSpace
  have hbase : 4 * q - 4 + 0 + N + 2 ≤ (q + N + 2) ^ 3 := by
    have h1 : 4 * q - 4 + 0 + N + 2 ≤ 4 * (q + N + 2) := by wr_omega
    have h2 : 4 ≤ (q + N + 2) ^ 2 := by wr_nlinarith
    have h3 : 4 * (q + N + 2) ≤ (q + N + 2) ^ 2 * (q + N + 2) := Nat.mul_le_mul_right _ h2
    have h4 : (q + N + 2) ^ 2 * (q + N + 2) = (q + N + 2) ^ 3 := by ring
    wr_omega
  calc (4 * q - 4 + 0 + N + 2) ^ (dFits_RM + 1)
      ≤ ((q + N + 2) ^ 3) ^ (dFits_RM + 1) := Nat.pow_le_pow_left hbase _
    _ = (q + N + 2) ^ (3 * (dFits_RM + 1)) := by rw [← pow_mul]
    _ ≤ (q + N + 2) ^ (3 * dFits_RM + 22 + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)

private theorem million_lt_cpFitsSpace (dFits_RM q N : ℕ) :
    1010000 < fitsSpace (3 * dFits_RM + 22) q N := by
  unfold fitsSpace
  have h1 : 2 ^ 23 ≤ (q + N + 2) ^ (3 * dFits_RM + 22 + 1) :=
    le_trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
      (Nat.pow_le_pow_left (by wr_omega : 2 ≤ q + N + 2) _)
  wr_omega

/-- Polynomial upper bound on `cpFitsCost`: lifts a polynomial bound on `RootedMinor`'s tester
`T_f_RM` to `fitsSpace (3 * dT_RM + 23) q N`. -/
theorem cpFitsCost_le_fitsSpace {T_f_RM : ℕ × ℕ → ℕ → ℕ} {dT_RM : ℕ}
    (hT : ∀ a d N, T_f_RM (a, d) N ≤ fitsSpace2 dT_RM a d N) (q N : ℕ) :
    cpFitsCost T_f_RM q N ≤ fitsSpace (3 * dT_RM + 23) q N := by
  unfold cpFitsCost
  have hrm : T_f_RM (4 * q - 4, 0) N ≤ fitsSpace (3 * dT_RM + 22) q N :=
    (hT (4 * q - 4) 0 N).trans (fitsSpace2_le_cpFitsSpace dT_RM q N)
  have hlin : 250 * q + 1000 ≤ fitsSpace (3 * dT_RM + 22) q N := by
    unfold fitsSpace
    wr_set X := q + N + 2
    have hX2 : 2 ≤ X := by dsimp only [X]; wr_omega
    have h1 : 250 * q + 1000 ≤ 500 * X := by dsimp only [X]; wr_omega
    have h2 : 500 ≤ X ^ 9 := (by decide : 500 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left hX2 9)
    calc 250 * q + 1000
        ≤ 500 * X := h1
      _ ≤ X ^ 9 * X := Nat.mul_le_mul_right X h2
      _ = X ^ 10 := (pow_succ X 9).symm
      _ ≤ X ^ (3 * dT_RM + 22 + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2 : 2 * fitsSpace (3 * dT_RM + 22) q N ≤ fitsSpace (3 * dT_RM + 23) q N := by
    unfold fitsSpace
    calc 2 * (q + N + 2) ^ (3 * dT_RM + 22 + 1)
        ≤ (q + N + 2) * (q + N + 2) ^ (3 * dT_RM + 22 + 1) :=
          Nat.mul_le_mul_right _ (by wr_omega)
      _ = (q + N + 2) ^ (3 * dT_RM + 23 + 1) := (pow_succ' (q + N + 2) (3 * dT_RM + 22 + 1)).symm
  wr_omega

private def fitsOk1 (q lim i : ℕ) : ℕ :=
  if 1000000 * (q + 1) ^ i ≤ lim then 1 else 0

private def fitsOk2 (q lim j : ℕ) : ℕ :=
  if 1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1) ≤ lim then 1 else 0

set_option maxHeartbeats 800000 in
theorem crookedPathsFits_meets {w dFits_RM : ℕ} {p : Program} {f rmFitsP : ℕ}
    {θ_RM : ℕ × ℕ → ℕ} {T_f_RM : ℕ × ℕ → ℕ → ℕ}
    (hp_proc : p.procs[f]? = some (crookedPathsFits rmFitsP))
    (hrmFits : Meets w p rmFitsP (thresholdFitsSpec2 w θ_RM dFits_RM T_f_RM)) :
    Meets w p f (thresholdFitsSpec w (cpThresh θ_RM) (3 * dFits_RM + 22) (cpFitsCost T_f_RM)) := by
  sep_enter ⟨q, N, r⟩ with hspfit
  let dF := 3 * dFits_RM + 22
  let fSp := fitsSpace dF q N
  have hspfit' : hp + fSp + r < 2 ^ w := hspfit
  have h1M_lt : 1010000 < fSp := million_lt_cpFitsSpace dFits_RM q N
  have h1M_w : 1010000 < 2 ^ w := by wr_omega
  have hw : 1 < 2 ^ w := by wr_omega
  have hq4_lt : 4 * q + 2 < 2 ^ w := by
    have h1 : 4 * (q + N + 2) ≤ fSp := by
      unfold fSp dF fitsSpace
      have hge2 : 2 ≤ q + N + 2 := by wr_omega
      have h2 : 4 ≤ (q + N + 2) ^ 2 := by wr_nlinarith
      have h3 : 4 * (q + N + 2) ≤ (q + N + 2) ^ 3 := by
        have := Nat.mul_le_mul_right (q + N + 2) h2; wr_nlinarith
      exact le_trans h3 (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    wr_omega
  have hN_lt : N < 2 ^ w := by
    have : q + N + 2 ≤ fSp := by
      unfold fSp dF fitsSpace; exact Nat.le_self_pow (by wr_omega) _
    wr_omega
  have hsp2_le : fitsSpace2 dFits_RM (4 * q - 4) 0 N ≤ fSp := fitsSpace2_le_cpFitsSpace dFits_RM q N
  sep_step -- if N < 1000000
  · -- `N < 1000000` -> `cpThresh θ_RM q > N`, write `0` at `hp`, return `hp + 1`!
    have hnot : ¬ cpThresh θ_RM q ≤ N := by
      unfold cpThresh cpBaseThresh
      have h1 : 1 ≤ (q + 1) ^ 8 := Nat.one_le_pow _ _ (by wr_omega)
      have h2 : 1 ≤ Nat.factorial (2 * q) := Nat.factorial_pos _
      have h3 : 1000000 ≤ 1000000 * (q + 1) ^ 8 * Nat.factorial (2 * q) := by wr_nlinarith
      wr_omega
    have hsp1 : fSp + r = 1 + ((fSp - 1) + r) := by wr_omega
    sep_apply (congrArg (Assn.free hp) hsp1)
    sep_apply cp_free_split hp 1 ((fSp - 1) + r)
    sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free, Assn.list_cons, Assn.list_nil])
    sep_apply (show Assn.free (hp + 1) ((fSp - 1) + r) =
        Assn.free (hp + 1) r * Assn.free (hp + 1 + r) (fSp - 1) by
      rw [Nat.add_comm (fSp - 1) r, cp_free_split])
    sep_apply cp_free_le_gc (hp + 1 + r) (fSp - 1)
    sep_apply (show Assn.free (hp + 1) r = Assn.block (hp + 1) ((hp + 1) - (hp + 1)) * Assn.free (hp + 1) r by
      rw [Nat.sub_self, Assn.block_zero, one_mul])
    sep_step -- mem[hp] := 0
    sep_apply (show (hp ↦ 0) = (hp ↦ if cpThresh θ_RM q ≤ N then 1 else 0) by simp [hnot])
    sep_step -- return hp + 1
    all_goals (first
      | (unfold cpFitsCost; dsimp only [fSp, dF] at *; push_cast; wr_omega)
      | (dsimp only [fSp, dF] at *; wr_omega))
  · -- `1000000 ≤ N`: test `1000000 * (q + 1)^8 * (2q)! ≤ N`!
    sep_step -- ok := 1
    sep_step -- acc := 1000000
    sep_step -- q1 := q + 1
    sep_for (fun i (st : ℕ × ℕ) =>
      ⟨[q, N, hp, fitsOk1 q N i, st.1, q + 1, i, st.2, 0, 0, 0],
        i ≤ 8 ∧ (1000000 * (q + 1) ^ i ≤ N → st.1 = 1000000 * (q + 1) ^ i) ∧ st.1 ≤ N,
        45 * (8 - i) + 220 * q + T_f_RM (4 * q - 4, 0) N + 450,
        [Assn.free hp (fSp + r)]⟩)
      with ⟨acc1, qDiv_old⟩
    · sep_step -- if ok == 1
      · have hle_i : 1000000 * (q + 1) ^ i ≤ N := by
          unfold fitsOk1 at hcond_1; by_contra h; simp [h] at hcond_1
        have hacc_eq : acc1 = 1000000 * (q + 1) ^ i := by
          have h := ‹1000000 * (q + 1) ^ i ≤ N → _› hle_i; exact h
        sep_step -- qDiv := N / q1
        sep_step -- if qDiv < acc
        · have hnot_S : ¬ 1000000 * (q + 1) ^ (i + 1) ≤ N := by
            rw [pow_succ, ← mul_assoc, ← hacc_eq, mul_le_iff_le_div (by wr_omega : 0 < q + 1), ← hqDiv]
            wr_omega
          sep_step -- ok := 0
          unfold fitsOk1; simp [hnot_S]
        · have hle_S : 1000000 * (q + 1) ^ (i + 1) ≤ N := by
            rw [pow_succ, ← mul_assoc, ← hacc_eq, mul_le_iff_le_div (by wr_omega : 0 < q + 1), ← hqDiv]
            wr_omega
          have hmul_eq : acc1 * (q + 1) = 1000000 * (q + 1) ^ (i + 1) := by
            rw [hacc_eq, pow_succ, ← mul_assoc]
          have hmul_lt : acc1 * (q + 1) < 2 ^ w := by wr_omega
          sep_step -- acc := acc * q1
          rw [hcond_1]; unfold fitsOk1; simp [hle_S]
      · have hnot_i : ¬ 1000000 * (q + 1) ^ i ≤ N := by
          unfold fitsOk1 at hcond_1; intro h; simp [h] at hcond_1
        have hnot_S : ¬ 1000000 * (q + 1) ^ (i + 1) ≤ N := by
          intro h
          have h1 : (q + 1) ^ i ≤ (q + 1) ^ (i + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
          have h2 := Nat.mul_le_mul_left 1000000 h1
          wr_omega
        sep_step -- skip
        unfold fitsOk1; simp [hnot_S, hnot_i]
    · -- After Loop 1 (`i = 8`): `limJ := q + q + 1`, Loop 2 (`j in 1 .. 2*q + 1`)!
      sep_step -- limJ := q + q + 1
      sep_for (fun j (st : ℕ × ℕ) =>
        ⟨[q, N, hp, fitsOk2 q N j, st.1, q + 1, 8, st.2, q + q + 1, j, 0],
          1 ≤ j ∧ j ≤ 2 * q + 1 ∧
            (1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1) ≤ N →
              st.1 = 1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1)) ∧
            st.1 ≤ N,
          90 * (2 * q + 1 - j) + T_f_RM (4 * q - 4, 0) N + 250,
          [Assn.free hp (fSp + r)]⟩)
        with ⟨acc2, qDiv2_old⟩
      · have hfac_step : Nat.factorial (j - 1) * j = Nat.factorial j := by
          have : j = (j - 1) + 1 := by wr_omega
          conv_rhs => rw [this, Nat.factorial_succ]
          rw [Nat.mul_comm]; congr 1
        sep_step -- if ok == 1
        · have hle_j : 1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1) ≤ N := by
            unfold fitsOk2 at hcond_1; by_contra h; simp [h] at hcond_1
          have hacc_eq : acc2 = 1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1) := by
            have h := ‹1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1) ≤ N → _› hle_j
            exact h
          sep_step -- qDiv := N / j
          sep_step -- if qDiv < acc
          · have hnot_S : ¬ 1000000 * (q + 1) ^ 8 * Nat.factorial j ≤ N := by
              rw [← hfac_step, ← mul_assoc, ← hacc_eq, mul_le_iff_le_div (by wr_omega : 0 < j)]
              wr_omega
            sep_step -- ok := 0
            all_goals (first
              | (unfold fitsOk2; simp only [Nat.add_sub_cancel, hnot_S, ↓reduceIte])
              | (intro h; exact absurd h hnot_S))
          · have hle_S : 1000000 * (q + 1) ^ 8 * Nat.factorial j ≤ N := by
              rw [← hfac_step, ← mul_assoc, ← hacc_eq, mul_le_iff_le_div (by wr_omega : 0 < j)]
              wr_omega
            have hmul_eq : acc2 * j = 1000000 * (q + 1) ^ 8 * Nat.factorial j := by
              rw [hacc_eq, mul_assoc, hfac_step]
            have hmul_lt : acc2 * j < 2 ^ w := by wr_omega
            sep_step -- acc := acc * j
            all_goals (first
              | (rw [hcond_1]; unfold fitsOk2; simp only [Nat.add_sub_cancel, hle_S, ↓reduceIte])
              | (intro _; exact hmul_eq))
        · have hnot_j : ¬ 1000000 * (q + 1) ^ 8 * Nat.factorial (j - 1) ≤ N := by
            unfold fitsOk2 at hcond_1; intro h; simp [h] at hcond_1
          have hnot_S : ¬ 1000000 * (q + 1) ^ 8 * Nat.factorial j ≤ N := by
            intro h
            have h1 : Nat.factorial (j - 1) ≤ Nat.factorial j := Nat.factorial_le (by wr_omega)
            have h2 := Nat.mul_le_mul_left (1000000 * (q + 1) ^ 8) h1
            wr_omega
          sep_step -- skip
          all_goals (first
            | (unfold fitsOk2; simp only [Nat.add_sub_cancel, hnot_S, hnot_j, ↓reduceIte])
            | (intro h; exact absurd h hnot_S))
      · -- After Loop 2 (`j = limJ = q + q + 1`, so `j - 1 = 2 * q`):
        sep_step -- if ok == 0
        · have hnot_base : ¬ cpBaseThresh q ≤ N := by
            unfold cpBaseThresh; unfold fitsOk2 at hcond_1
            rw [hlimJ, show q + q + 1 - 1 = 2 * q by wr_omega] at hcond_1
            by_contra h
            simp only [h, ↓reduceIte] at hcond_1; wr_omega
          have hnot : ¬ cpThresh θ_RM q ≤ N := fun h => hnot_base (le_trans (le_max_left _ _) h)
          have hsp1 : fSp + r = 1 + ((fSp - 1) + r) := by wr_omega
          sep_apply (congrArg (Assn.free hp) hsp1)
          sep_apply cp_free_split hp 1 ((fSp - 1) + r)
          sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free, Assn.list_cons, Assn.list_nil])
          sep_apply (show Assn.free (hp + 1) ((fSp - 1) + r) =
              Assn.free (hp + 1) r * Assn.free (hp + 1 + r) (fSp - 1) by
            rw [Nat.add_comm (fSp - 1) r, cp_free_split])
          sep_apply cp_free_le_gc (hp + 1 + r) (fSp - 1)
          sep_apply (show Assn.free (hp + 1) r = Assn.block (hp + 1) ((hp + 1) - (hp + 1)) * Assn.free (hp + 1) r by
            rw [Nat.sub_self, Assn.block_zero, one_mul])
          sep_step -- mem[hp] := 0
          sep_apply (show (hp ↦ 0) = (hp ↦ if cpThresh θ_RM q ≤ N then 1 else 0) by simp [hnot])
          sep_step -- return hp + 1
          all_goals (dsimp only [fSp, dF] at *; wr_omega)
        · have hbase_le : cpBaseThresh q ≤ N := by
            unfold cpBaseThresh; unfold fitsOk2 at hcond_1
            rw [hlimJ, show q + q + 1 - 1 = 2 * q by wr_omega] at hcond_1
            by_contra h
            simp only [h, ↓reduceIte] at hcond_1; wr_omega
          have hiff : (cpThresh θ_RM q ≤ N) ↔ (θ_RM (4 * q - 4, 0) ≤ N) := by
            unfold cpThresh; exact ⟨fun h => le_trans (le_max_right _ _) h, fun h => max_le hbase_le h⟩
          have hfree_rm : fSp + r = fitsSpace2 dFits_RM (4 * q - 4) 0 N + ((fSp - fitsSpace2 dFits_RM (4 * q - 4) 0 N) + r) := by
            wr_omega
          sep_step -- if q < 2
          · have h40 : 4 * q - 4 = 0 := by wr_omega
            rw [h40] at hfree_rm hiff hsp2_le
            sep_apply (congrArg (Assn.free hp) hfree_rm)
            sep_step from (0, 0, N, (fSp - fitsSpace2 dFits_RM 0 0 N) + r)
            sep_apply (show Assn.free v ((fSp - fitsSpace2 dFits_RM 0 0 N) + r) =
                Assn.free v r * Assn.free (v + r) (fSp - fitsSpace2 dFits_RM 0 0 N) by
              rw [Nat.add_comm _ r, cp_free_split])
            sep_apply cp_free_le_gc (v + r) (fSp - fitsSpace2 dFits_RM 0 0 N)
            sep_apply (show (hp ↦ if θ_RM (0, 0) ≤ N then 1 else 0) =
                (hp ↦ if cpThresh θ_RM q ≤ N then 1 else 0) by simp [hiff])
            sep_step -- return v
            all_goals (first | (rw [h40]; dsimp only [fSp, dF] at *; wr_omega) | (dsimp only [fSp, dF] at *; wr_omega))
          · sep_apply (congrArg (Assn.free hp) hfree_rm)
            have h4q_eq : q + q + q + q - 4 = 4 * q - 4 := by wr_omega
            sep_step from (4 * q - 4, 0, N, (fSp - fitsSpace2 dFits_RM (4 * q - 4) 0 N) + r)
            sep_apply (show Assn.free v ((fSp - fitsSpace2 dFits_RM (4 * q - 4) 0 N) + r) =
                Assn.free v r * Assn.free (v + r) (fSp - fitsSpace2 dFits_RM (4 * q - 4) 0 N) by
              rw [Nat.add_comm _ r, cp_free_split])
            sep_apply cp_free_le_gc (v + r) (fSp - fitsSpace2 dFits_RM (4 * q - 4) 0 N)
            sep_apply (show (hp ↦ if θ_RM (4 * q - 4, 0) ≤ N then 1 else 0) =
                (hp ↦ if cpThresh θ_RM q ≤ N then 1 else 0) by simp [hiff])
            sep_step -- return v
            all_goals (dsimp only [fSp, dF] at *; wr_omega)
      all_goals (first | (unfold fitsOk1 fitsOk2; simp) | (simp; wr_omega))
    all_goals (first | (unfold fitsOk1; simp [show 1000000 ≤ N by wr_omega]) | (simp; wr_omega) | (unfold cpFitsCost; simp only [Nat.sub_zero]; push_cast; wr_omega))


end MinorDecomp
