module

public import MinorDecomp.Wall.FlatTransAlgoFillBlock
import MinorDecomp.Wram.FastArithHook

/-!
# Reusing allocation workspace between forest passes

The native component procedure takes a tank of zero cells and allocation
credits. Its output occupies the same region with arbitrary contents.
The forest driver clears that owned region with standard filling and
reserves one credit per cell for the next component call. This file proves
that reset with its full linear cost, including the reserved credits.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Clear an owned workspace for a subsequent allocating procedure. -/
wram_def flatResetTank (fillP : ℕ) (a, n) {
  unused := fillP(a, n, 0)
  return 0
}

/-- Resetting arbitrary owned cells produces zero cells and the credits needed
by the allocation interface. -/
def flatResetTankSpec (w : ℕ) : Spec ℕ where
  pre := fun n args => ⨆ a : ℕ,
    ⌜args = [a, n] ∧ 1 < 2 ^ w⌝ * Assn.block a n
  post := fun n args ret => ⨆ a : ℕ,
    ⌜args = [a, n] ∧ ret = 0⌝ * Assn.tank a n

/-- Resetting takes `15n + 40` credits: the standard fill cost, call overhead,
and the `n` credits retained in the returned tank. -/
theorem flatResetTank_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hproc : p.procs[f]? = some (flatResetTank fillP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10)) :
    Meets w p f ((flatResetTankSpec w).withCost fun n _ => 15 * n + 40) := by
  sep_enter n with hw
  sep_step from (n, 0)
  dsimp only [Spec.withCost, flatResetTankSpec, Assn.tank, Assn.free]
  sep_run

/-- Workspace resetting has no random instructions. -/
theorem flatResetTank_noRand (fillP : ℕ) : (flatResetTank fillP).NoRand := by
  simp [flatResetTank, Stmt.NoRand]

end

end MinorDecomp.Wall
