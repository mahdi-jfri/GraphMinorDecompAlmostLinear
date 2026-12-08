module

public import MinorDecomp.Planar.Statement
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Evaluating the planar forcing bound

Section 15 gives the bound as a product of two powers. The driver only needs
its value if it fits the size cap. Before multiplying, divide the cap by the
base. This tests the product without overflowing a word.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Repeated multiplication with a positive base and an upper cap. The
result is zero when the product would exceed the cap. -/
wram_def forcingMulPow (a, base, exp, cap) {
  i := 0
  q := cap / base
  while i < exp {
    if q < a { return 0 }
    a := a * base
    i := i + 1
  }
  return a
}

/-- The capped exponentiation used to evaluate the planar forcing bound. -/
def forcingMulPowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, base, exp, cap) args =>
    ⌜args = [a, base, exp, cap] ∧ 0 < base ∧ a ≤ cap ∧ cap < 2 ^ w ∧
      base < 2 ^ w ∧ exp < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (a, base, exp, cap) _ v =>
    ⌜v = if a * base ^ exp ≤ cap then a * base ^ exp else 0⌝

private theorem mulPow_stop {a base exp cap i : ℕ}
    (hb : 0 < base) (hi : i < exp) (h : cap / base < a * base ^ i) :
    ¬ a * base ^ exp ≤ cap := by
  intro hle
  have hp : base ^ (i + 1) ≤ base ^ exp := Nat.pow_le_pow_right hb hi
  have hprod := (Nat.mul_le_mul_left a hp).trans hle
  rw [Nat.pow_succ, ← Nat.mul_assoc] at hprod
  exact Nat.not_le_of_lt h ((Nat.le_div_iff_mul_le hb).mpr hprod)

/-- The cap test precedes each multiplication, so all intermediate products
fit. The cost is linear in the exponent. -/
theorem forcingMulPow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some forcingMulPow) :
    Meets w p f ((forcingMulPowSpec w).withCost fun x _ => 50 * x.2.2.1 + 25) := by
  sep_enter ⟨a, base, exp, cap⟩ with hb hac hc hbFit heFit hw
  sep_step
  sep_step
  sep_while (fun st : ℕ × ℕ =>
      (⟨[st.2, base, exp, cap, st.1, cap / base],
        st.1 ≤ exp ∧ st.2 = a * base ^ st.1 ∧ st.2 ≤ cap,
        40 * (exp - st.1) + 10, []⟩ : SInv))
      (fun st => exp - st.1) from (0, a) with ⟨i, cur⟩
  · sep_step
    · have hstop : ¬ a * base ^ exp ≤ cap := mulPow_stop hb hcond (hinv_1 ▸ hcond_1)
      have hout : (if a * base ^ exp ≤ cap then a * base ^ exp else 0) = 0 := ite_eq_right hstop
      sep_run
    · have hmul : cur * base ≤ cap := (Nat.le_div_iff_mul_le hb).mp hcond_1
      have hEq : cur * base = a * base ^ (i + 1) := by rw [hinv_1, Nat.pow_succ, Nat.mul_assoc]
      sep_run
  · have hi : i = exp := by wr_omega
    have heq : cur = a * base ^ exp := hi ▸ hinv_1
    have hout : (if a * base ^ exp ≤ cap then a * base ^ exp else 0) = cur :=
      (ite_eq_left (heq ▸ hinv_2)).trans heq.symm
    sep_run

/-- Evaluate the Section 15 forcing bound with an input-size cap. A zero
return certifies that the positive bound exceeds the cap. -/
wram_def cappedForcingBound (powP : ℕ) (n, cap) {
  if cap {
    p2 := powP(1, 2, 15 * n, cap)
    if p2 {
      bound := powP(p2, n, 8 * n, cap)
      return bound
    } else {
      return 0
    }
  } else {
    return 0
  }
}

def cappedForcingBoundSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, cap) args =>
    ⌜args = [n, cap] ∧ 0 < n ∧ 15 * n < 2 ^ w ∧ cap < 2 ^ w⌝
  post := fun (n, cap) _ v =>
    ⌜v = if planarForcingBound n ≤ cap then planarForcingBound n else 0⌝

/-- The runtime evaluator uses a linear number of word operations in the
order of the target and returns the exact Section 15 value if it fits. -/
theorem cappedForcingBound_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (cappedForcingBound powP))
    (hpow : p.procs[powP]? = some forcingMulPow) :
    Meets w p f ((cappedForcingBoundSpec w).withCost fun x _ => 1150 * x.1 + 110) := by
  have hm := forcingMulPow_meets (w := w) hpow
  sep_enter ⟨n, cap⟩ with hn hnFit hcap
  have hpowPos : 0 < 2 ^ (15 * n) := Nat.pow_pos (by decide)
  have hfactor : 1 ≤ n ^ (8 * n) := Nat.pow_pos hn
  have hmin : 2 ^ (15 * n) ≤ planarForcingBound n := by
    unfold planarForcingBound
    exact Nat.le_mul_of_pos_right _ hfactor
  have hw : 2 < 2 ^ w := by wr_omega
  sep_step
  · sep_step from (1, 2, 15 * n, cap)
    simp only [Nat.one_mul] at hp2
    have p2le : p2 ≤ cap := by
      rw [hp2]
      split <;> wr_omega
    have p2fit : p2 < 2 ^ w := p2le.trans_lt hcap
    sep_step
    · have hle : 2 ^ (15 * n) ≤ cap := by
        by_contra h
        exact hcond_1 (hp2.trans (ite_eq_right h))
      have hval : p2 = 2 ^ (15 * n) := hp2.trans (ite_eq_left hle)
      have hExp : 8 * n < 2 ^ w := by wr_omega
      have hnfit : n < 2 ^ w := by wr_omega
      sep_step from (p2, n, 8 * n, cap)
      have hout : bound = (if planarForcingBound n ≤ cap then planarForcingBound n else 0) := by
        have heq : p2 * n ^ (8 * n) = planarForcingBound n := by
          rw [hval, planarForcingBound]
        split at hbound
        · rename_i h
          rw [ite_eq_left (heq ▸ h)]
          exact hbound.trans heq
        · rename_i h
          rw [ite_eq_right (heq ▸ h)]
          exact hbound
      have hfitBound : bound < 2 ^ w := by
        rw [hout]
        split <;> wr_omega
      sep_run
    · have hneg : ¬ planarForcingBound n ≤ cap := by
        intro h
        have hle : 2 ^ (15 * n) ≤ cap := hmin.trans h
        have he := hp2.trans (ite_eq_left hle)
        wr_omega
      have hout : (if planarForcingBound n ≤ cap then planarForcingBound n else 0) = 0 :=
        ite_eq_right hneg
      sep_run
  · have hneg : ¬ planarForcingBound n ≤ cap := by wr_omega
    have hout : (if planarForcingBound n ≤ cap then planarForcingBound n else 0) = 0 :=
      ite_eq_right hneg
    sep_run

end MinorDecomp
