module

public import MinorDecomp.Lean.DownSicStep
public import MinorDecomp.Lean.DownWLLoop
import MinorDecomp.Wram.FastArithHook

/-!
# The loop of Lemma 9.2

The loop `dwLoop` of Lemma 9.9 with the turns of Lemma 9.2 (`scStep_meets`). Its proof is an
immediate specialization of `dwLoop_meets_gen`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

namespace SBDState

/-- **Lemma 9.2 as a loop.** -/
abbrev scLoopSpec (w : ℕ) : Spec DwLoopIn :=
  dwLoopSpecGen w ScPre ScOut

theorem scLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (dwLoop stepP))
    (hstep : Meets w p stepP ((scStepSpec w).withCost fun x _ =>
      dwStepCost x.k (saF x.S0 (x.q.getD x.i 0)))) :
    Meets w p f ((scLoopSpec w).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30) :=
  dwLoop_meets_gen hp hstep (fun h => h.top.pos) (fun h => ScInv.init h)

end SBDState

end MinorDecomp
