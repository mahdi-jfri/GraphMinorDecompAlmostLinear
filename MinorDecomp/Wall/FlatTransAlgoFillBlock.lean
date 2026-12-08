module

public import WordRAM.Std.Array
public import WordRAM.Sep.Layouts
import MinorDecomp.Wram.FastArithHook

/-!
# Filling a workspace with unknown contents

The escape and component procedures return owned work blocks whose values
are not specified. The forest driver clears those blocks with the
standard `fill` program. This file gives that existing program a block
specification, using the separation rules for existential preconditions.
It adds no new implementation of filling.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Fill a block of `n` cells, regardless of its old contents. -/
def flatFillBlockSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, v) args => ⨆ a : ℕ,
    ⌜args = [a, n, v] ∧ 1 < 2 ^ w⌝ * Assn.block a n
  post := fun (n, v) args ret => ⨆ a : ℕ,
    ⌜args = [a, n, v] ∧ ret = 0⌝ * Assn.list a (List.replicate n v)

/-- The list specification of standard filling implies its block specification,
with the same cost function. -/
theorem flatFillBlock_meets_of_fill {w : ℕ} {p : Program} {f : ℕ} {T : ℕ → ℕ}
    (hf : Meets w p f ((fillSpec w).withCost fun x _ => T x.1.length)) :
    Meets w p f ((flatFillBlockSpec w).withCost fun x _ => T x.1) := by
  rcases hf with ⟨body, hbody, htri⟩
  refine ⟨body, hbody, fun ⟨n, v⟩ args => ?_⟩
  have h1 : Tri w p (fun ρ => ⨆ l : List ℕ, ⌜l.length = n⌝ *
      (⌜ρ = argRegs args⌝ * (⨆ a : ℕ, ⌜args = [a, n, v] ∧ 1 < 2 ^ w⌝ *
        Assn.list a l * ($ (T n))))) body
      (fun o _ => ⨆ a : ℕ, ⌜args = [a, n, v] ∧ o.value = 0⌝ *
        Assn.list a (List.replicate n v)) := by
    refine Tri.exists_pre fun l => Tri.pure_pre fun hl => ?_
    subst hl
    exact (htri (l, v) args).mono_pre fun ρ => by
      simp only [Spec.withCost, fillSpec, Assn.mul_iSup, Assn.iSup_mul]
      exact le_rfl
  apply h1.mono_pre
  intro ρ
  simp only [Spec.withCost, flatFillBlockSpec, Assn.block, Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.iSup_le_iff'.mpr fun a => Assn.iSup_le_iff'.mpr fun l => ?_
  exact Assn.le_iSup_of l (Assn.le_iSup_of a (le_of_eq (by ac_rfl)))

/-- The existing standard fill clears an arbitrary owned block in `14n + 10` steps. -/
theorem flatFillBlock_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some fill) :
    Meets w p f ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10) :=
  flatFillBlock_meets_of_fill (T := fun n => 14 * n + 10) (fill_meets hproc)

end

end MinorDecomp.Wall
