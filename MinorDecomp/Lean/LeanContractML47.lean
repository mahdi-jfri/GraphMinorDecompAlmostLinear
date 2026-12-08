module

public import MinorDecomp.Lean.LeanContractMain
public import MinorDecomp.Lean.ML44Main
public import MinorDecomp.Lean.ML45Main
public import MinorDecomp.Lean.ML48Main
import MinorDecomp.Wram.FastArithHook

/-!
# `LeanContract` from Main Lemma 4.7

Main Lemmas 4.4, 4.5 and 4.8 are proved as modules (`mainLemma44`, `mainLemma45` and
`mainLemma48`). So `LeanContract` follows from the contract `MainLemma47` of Main Lemma 4.7 alone,
by `leanContract_of_mainLemmas`.
-/

@[expose] public section

namespace MinorDecomp

/-- **`LeanContract` from Main Lemma 4.7** (Korhonen, Theorem 1.2): Main Lemmas 4.4, 4.5 and 4.8
are proved (`mainLemma44`, `mainLemma45`, `mainLemma48`), so only Main Lemma 4.7 is left. -/
theorem leanContract_of_mainLemma47 (H47 : MainLemma47) : LeanContract :=
  leanContract_of_mainLemmas mainLemma44 mainLemma45 H47 mainLemma48

end MinorDecomp
