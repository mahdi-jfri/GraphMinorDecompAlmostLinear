module

public import MinorDecomp.Lean.TubrAlgoStage
public import MinorDecomp.Lean.LeanContractML47
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Theorem 1.2 (`LeanContract`)

Discharges `LeanContract` (deterministic linear-time `k`-lean tree decomposition on the Word RAM)
unconditionally by applying `leanContract_of_mainLemma47` to `mainLemma47`.
-/

@[expose] public section

namespace MinorDecomp

/-- **Korhonen, Theorem 1.2 (`LeanContract`)**: deterministic Word-RAM algorithm computing a
`k`-lean tree decomposition of a simple graph in time `2^{O(k²)} (‖G‖ + 1)`. -/
theorem leanContract : LeanContract :=
  leanContract_of_mainLemma47 mainLemma47

end MinorDecomp
