module

public import MinorDecomp.Dyn.WramHeightDriver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Model of the Outer Unbalanced-Prefix Loop (`[Dyn2023, §6.2, Claim 6.3]`)

Defines `hiUnbalLoopModel`, the pure model of the loop `hiGetUnbalLoop`
(`WramHeightDriver.lean`): it runs the step model `hiUnbalStepModel` until the stack is empty.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section WramUnbalDriver

/-- Run `hiUnbalStepModel` until `st.stN` is empty (bounded by `fuel` steps). -/
def hiUnbalLoopModel (cap a : ℕ) (leftList rightList heightList sizeList seqHList seqNList : List ℕ) :
    ℕ → HiUnbalState → HiUnbalState
  | 0, st => st
  | fuel + 1, st =>
    if 0 < st.stN.length then
      hiUnbalLoopModel cap a leftList rightList heightList sizeList seqHList seqNList fuel
        (hiUnbalStepModel cap a leftList rightList heightList sizeList seqHList seqNList st)
    else st

end WramUnbalDriver

end MinorDecomp.Dyn
