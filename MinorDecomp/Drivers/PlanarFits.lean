module

public import MinorDecomp.Drivers.ForcingBound
public import MinorDecomp.Drivers.WidthFits
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Fitting the planar branch into words

On a planar-target miss the driver tests width at the forcing bound. The
width routine's threshold includes the width itself. The tester can therefore
cap the computation at the input size and return zero if the planar branch
would exceed its capacity.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Return a positive forcing width when its width-test threshold fits. -/
wram_def fittingPlanarWidth (boundP fitsP : ℕ) (n, sz, h) {
  k := boundP(n, sz)
  if k {
    scratchEnd := fitsP(k, sz, h)
    if mem[h] {
      return k
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- The cap for the width tester uses the input size in place of the
width, which is at most that size whenever the capped evaluator succeeds. -/
def fittingPlanarWidthSpec (w d : ℕ) (θ : ℕ → ℕ) (T : ℕ → ℕ → ℕ) :
    Spec (ℕ × ℕ) where
  pre := fun (n, N) args => ⨆ h : ℕ,
    let k := planarForcingBound n
    let budget := if k ≤ N then T k N else 0
    ⌜args = [n, N, h] ∧ 0 < n ∧ 15 * n < 2 ^ w ∧
      h + fitsSpace d N N < 2 ^ w⌝ *
    Assn.free h (fitsSpace d N N) * $ ((1150 * n + budget + 200 : ℕ) : ℤ)
  post := fun (n, N) _ q =>
    ⌜q = if planarForcingBound n ≤ N ∧ θ (planarForcingBound n) ≤ N
      then planarForcingBound n else 0⌝

/-- The planar branch evaluates both conditions on the Word RAM with a
fixed polynomial capacity requirement. -/
theorem fittingPlanarWidth_meets {w d : ℕ} {p : Program} {f boundP fitsP : ℕ}
    {θ : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (fittingPlanarWidth boundP fitsP))
    (hb : Meets w p boundP ((cappedForcingBoundSpec w).withCost
      fun x _ => 1150 * x.1 + 110))
    (hf : Meets w p fitsP (thresholdFitsSpec w θ d T)) :
    Meets w p f (fittingPlanarWidthSpec w d θ T) := by
  sep_enter ⟨n, N⟩ with hn hnFit hspace
  let K := planarForcingBound n
  have hbase : N + N + 2 ≤ fitsSpace d N N := by
    unfold fitsSpace
    exact Nat.le_self_pow (by wr_omega) _
  have hfit : N < 2 ^ w := by wr_omega
  have hKpos : 0 < K := planarForcingBound_pos n
  sep_step from (n, N)
  have hk0 : k = (if K ≤ N then K else 0) := by assumption
  have hkfit : k < 2 ^ w := by
    rw [hk0]
    split <;> wr_omega
  sep_step
  · have hKle : K ≤ N := by
      by_contra h
      exact hcond (hk0.trans (ite_eq_right h))
    have hkEq : k = K := hk0.trans (ite_eq_left hKle)
    rw [hkEq]
    have hsle : fitsSpace d K N ≤ fitsSpace d N N := by
      unfold fitsSpace
      exact Nat.pow_le_pow_left (by wr_omega) _
    have hfree : fitsSpace d N N =
        fitsSpace d K N + (fitsSpace d N N - fitsSpace d K N) := by wr_omega
    have hbEq : (if planarForcingBound n ≤ N then T (planarForcingBound n) N else 0) =
        T K N := ite_eq_left hKle
    rw [hbEq, hfree]
    sep_step from (K, N, fitsSpace d N N - fitsSpace d K N)
    have hkFit : K < 2 ^ w := hKle.trans_lt hfit
    have hOne : 1 < 2 ^ w := by wr_omega
    by_cases ht : θ K ≤ N
    · have hbit : (if θ K ≤ N then (1 : ℕ) else 0) = 1 := ite_eq_left ht
      have hout : (if planarForcingBound n ≤ N ∧ θ (planarForcingBound n) ≤ N
          then planarForcingBound n else 0) = K := ite_eq_left ⟨hKle, ht⟩
      rw [hbit]
      sep_run
      exact (Assn.noDebt_credits (by wr_omega)).mul
        ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))
    · have hbit : (if θ K ≤ N then (1 : ℕ) else 0) = 0 := ite_eq_right ht
      have hout : (if planarForcingBound n ≤ N ∧ θ (planarForcingBound n) ≤ N
          then planarForcingBound n else 0) = 0 := ite_eq_right (fun hh => ht hh.2)
      rw [hbit]
      sep_run
      exact (Assn.noDebt_credits (by wr_omega)).mul
        ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))
  · have hKgt : ¬ K ≤ N := by
      intro h
      have he := hk0.trans (ite_eq_left h)
      wr_omega
    have hno : ¬ (planarForcingBound n ≤ N ∧ θ (planarForcingBound n) ≤ N) :=
      fun h => hKgt h.1
    have hout : (if planarForcingBound n ≤ N ∧ θ (planarForcingBound n) ≤ N
      then planarForcingBound n else 0) = 0 := ite_eq_right hno
    sep_run

end MinorDecomp
