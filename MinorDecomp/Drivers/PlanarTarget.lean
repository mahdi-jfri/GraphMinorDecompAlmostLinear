module

public import MinorDecomp.Planarity.Program
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Testing whether the target is planar

The driver of Theorem 2.1 uses only the flag from the planarity test.
The spherical rotation system proves that a positive flag is correct.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Planarity

/-- Read the planarity flag for the target's incidence arrays (Section 2,
the planar branch of Decompose). -/
wram_def planarTarget (testP : ℕ) (o, nb, ed, n, m, h) {
  flag := testP(o, nb, ed, n, m, h)
  return flag
}

/-- The flag is one exactly when the target embeds in the sphere. -/
def planarTargetSpec (w : ℕ) : Spec Graph where
  pre := (planaritySpec w).pre
  post H args v := ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (h : ℕ),
    ⌜args = [o, nb, ed, H.n, H.m, h] ∧ (v = 0 ∨ v = 1) ∧
      (v = 1 ↔ H.EmbedsIn 2 True)⌝ * incArrays o nb ed H

/-- Testing the flag adds constant overhead to the linear-time planarity test. -/
theorem planarTarget_meets {w : ℕ} {p : Program} {f testP : ℕ}
    (hp : p.procs[f]? = some (planarTarget testP))
    (htest : Meets w p testP ((planaritySpec w).withCost fun H _ => planarityCost H.n H.m)) :
    Meets w p f ((planarTargetSpec w).withCost fun H _ => planarityCost H.n H.m + 20) := by
  unfold planarTargetSpec Spec.withCost planaritySpec at *
  sep_enter H with hH hspace
  sep_step from H with hflag
  rcases hflag with hv | hv
  · subst flag
    simp only [ite_eq_left]
    sep_run
  · subst flag
    simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 0), rotSystem]
    sep_run
    exact ⟨fun _ => h_2.embedsIn h_1, fun _ => rfl⟩

end MinorDecomp
