module

public import MinorDecomp.Statement.Main
import MinorDecomp.Nest.Lemma107ContractProof
import MinorDecomp.Drivers.MainTheorems

/-!
# Graph minor decomposition in almost-linear time: solutions

This file proves the statements of `Comparator/Challenge.lean`, Theorems 2.1 and 2.2 of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026, Section 2.1). Both proofs have no hypothesis.

* `MinorDecomp.theorem_2_1` (`DecompositionStatement`) is `theorem_2_1_of_lemma107`
  (`MinorDecomp/Drivers/MainTheorems.lean`) applied to the contract of Lemma 10.7,
  `lemma107Contract` (`MinorDecomp/Nest/Lemma107ContractProof.lean`).
* `MinorDecomp.theorem_2_2` (`SocietyStatement`) is `theorem_2_2_of_modules`
  (`MinorDecomp/Drivers/MainTheorems.lean`).
-/

public section

namespace MinorDecomp

/-- **Theorem 2.1** (Almost-linear graph minor decomposition). -/
theorem theorem_2_1 : DecompositionStatement :=
  theorem_2_1_of_lemma107 lemma107Contract

/-- **Theorem 2.2** (Almost-linear algorithm for societies). -/
theorem theorem_2_2 : SocietyStatement :=
  theorem_2_2_of_modules

end MinorDecomp
