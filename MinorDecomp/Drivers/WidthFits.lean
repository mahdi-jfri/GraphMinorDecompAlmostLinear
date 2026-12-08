module

public import MinorDecomp.Drivers.WidthTest
import WordRAM.Syntax
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The capacity test for the width routine

The lean routine is called with the tested width plus two. The width tester
checks both the lean threshold and that the shifted parameter is at most the
input size. This makes the marker and word budgets fit a fixed polynomial.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

def widthThreshold (θ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (k + 2) (θ (k + 2))

def widthFitsCost (T : ℕ → ℕ → ℕ) (k N : ℕ) : ℕ :=
  T (k + 2) N + 30

def widthFitsDegree (d : ℕ) : ℕ := 2 * d + 1

/-- Test the shifted threshold of Lemma 5.3. -/
wram_def widthFits (leanFitsP : ℕ) (k, sz, h) {
  shifted := k + 2
  if sz < shifted {
    mem[h] := 0
    return h + 1
  } else {
    v := leanFitsP(shifted, sz, h)
    return v
  }
}

private theorem widthFitsSpace_go (d k N : ℕ) :
    fitsSpace d (k + 2) N ≤ fitsSpace (widthFitsDegree d) k N := by
  unfold fitsSpace widthFitsDegree
  rw [show 2 * d + 1 + 1 = 2 * (d + 1) by wr_omega, Nat.pow_mul]
  apply Nat.pow_le_pow_left
  wr_nlinarith [Nat.zero_le ((k + N) ^ 2)]

private theorem widthFitsSpace_parameter (d k N : ℕ) :
    k + N + 2 ≤ fitsSpace d k N := by
  unfold fitsSpace
  exact Nat.le_self_pow (by wr_omega) _

/-- Polynomial upper bound on `widthFitsCost`: lifts a polynomial bound on the underlying
lean tester `T` to `fitsSpace (2 * dT + 7) k N`. -/
theorem widthFitsCost_le_fitsSpace {T : ℕ → ℕ → ℕ} {dT : ℕ}
    (hT : ∀ h N, T h N ≤ fitsSpace dT h N) (k N : ℕ) :
    widthFitsCost T k N ≤ fitsSpace (2 * dT + 7) k N := by
  unfold widthFitsCost
  have h1 : T (k + 2) N ≤ fitsSpace (widthFitsDegree dT) k N :=
    (hT (k + 2) N).trans (widthFitsSpace_go dT k N)
  have hS1 : 1 ≤ fitsSpace (widthFitsDegree dT) k N := one_le_fitsSpace _ k N
  have h32 : 32 ≤ (k + N + 2) ^ 6 :=
    (by decide : 32 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by wr_omega) 6)
  calc T (k + 2) N + 30
      ≤ 32 * fitsSpace (widthFitsDegree dT) k N := by wr_omega
    _ ≤ (k + N + 2) ^ 6 * (k + N + 2) ^ (widthFitsDegree dT + 1) := Nat.mul_le_mul_right _ h32
    _ = (k + N + 2) ^ (2 * dT + 7 + 1) := by
        rw [← Nat.pow_add]; unfold widthFitsDegree; congr 1; wr_omega

/-- Correctness and capacity of the threshold test for Lemma 5.3. -/
theorem widthFits_meets {w : ℕ} {p : Program} {f leanFitsP d : ℕ}
    {θ : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (widthFits leanFitsP))
    (hc : Meets w p leanFitsP (thresholdFitsSpec w θ d T)) :
    Meets w p f (thresholdFitsSpec w (widthThreshold θ) (widthFitsDegree d) (widthFitsCost T)) := by
  sep_enter ⟨k, N, r⟩ with hspace
  let small := fitsSpace d (k + 2) N
  let big := fitsSpace (widthFitsDegree d) k N
  have hle : small ≤ big := widthFitsSpace_go d k N
  have hparam : k + N + 2 ≤ big := widthFitsSpace_parameter _ _ _
  have h1 : 1 ≤ big := by wr_omega
  have hfit : k + 2 < 2 ^ w := by wr_omega
  have hfree0 : big + r = 1 + (r + (big - 1)) := by wr_omega
  have hfree1 : big + r = small + (r + (big - small)) := by wr_omega
  sep_step
  sep_step
  · have hneg : ¬ widthThreshold θ k ≤ N :=
      fun h => Nat.not_le_of_lt hcond ((le_max_left _ _).trans h)
    have hout : (if widthThreshold θ k ≤ N then 1 else 0) = 0 := ite_eq_right hneg
    rw [hfree0]
    sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
    sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
    sep_step
    sep_run
    rw [hout]
    simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
      Nat.sub_self, Assn.block_zero, mul_one]
    unfold widthFitsCost
    sep_entail
  · have htest : (widthThreshold θ k ≤ N) = (θ (k + 2) ≤ N) := by
      exact propext (max_le_iff.trans (and_iff_right hcond))
    rw [hfree1]
    sep_step from (k + 2, N, r + (big - small))
    have hv : v ≤ hp_1 + big := by wr_omega
    have hvfit : v < 2 ^ w := by wr_omega
    sep_apply Assn.free_add' v r (big - small)
    have hbit : (if θ (k + 2) ≤ N then (1 : ℕ) else 0) =
        (if widthThreshold θ k ≤ N then 1 else 0) := if_congr (Iff.of_eq htest.symm) rfl rfl
    rw [hbit]
    unfold widthFitsCost
    sep_run

end MinorDecomp
