/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Wram.PartrecEval
import MinorDecomp.Wram.FastArithHook

/-!
# Constant Evaluator Entry (`bandConstSpec`) for Lemma 10.7

Provides `exists_bandConst_of_computable`, implementing the `constEntry` (`bandConstSpec w D T_D`,
`MinorDecomp/Surface/Lemma101Contracts.lean`) for **Lemma 10.7** (`lem:band-step`:
"For `p ≥ 5` compute an integer `D`"), via the shared universal evaluator
`partrecEval1_of_computable` (`MinorDecomp/Wram/PartrecEval.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- **Exact constant evaluator for Lemma 10.7 (`bandConstSpec`).**

For every total computable function `D : ℕ → ℕ`, there exist a computable time-and-space bound
`T_D : ℕ → ℕ` and one deterministic linkable `Module String` with entry `entry` meeting
`bandConstSpec w D T_D` at every word size `w`. Discharges `constEntry` for both
`Lemma107Contract` (`MinorDecomp/Surface/Lemma101Contracts.lean`) and `Lemma107PlanarContract`
(`MinorDecomp/Nest/Lemma108Contract.lean`). -/
public theorem exists_bandConst_of_computable {D : ℕ → ℕ} (hD : Computable D) :
    ∃ (T_D : ℕ → ℕ), Computable T_D ∧ ∃ (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (bandConstSpec w D T_D) := by
  obtain ⟨T_D, m, entry, hTD, hnr, hnd, hmem, hmeets⟩ := partrecEval1_of_computable hD
  refine ⟨T_D, hTD, m, entry, hnr, hnd, hmem, fun w p idx hpl => ?_⟩
  exact (hmeets w p idx hpl).conseq (fun ⟨q, rem⟩ args =>
    (iSup_le fun hp => le_iSup_of_le hp
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (fun _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1.1, h1.2.2.2⟩, h2, h3⟩) le_rfl) le_rfl)).trans
      (Assn.le_mul_gc _))
    (fun _ _ _ => Assn.le_mul_gc _)

end MinorDecomp
