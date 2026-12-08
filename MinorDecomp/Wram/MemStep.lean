module

public meta import Lean
import MinorDecomp.Wram.FastArithHook

/-!
# Membership in a list of entries, one step per entry

The proofs about modules look up a procedure with a proof of `(n, b) ∈ m.procs`, where `m.procs`
unfolds to a list of explicit entries. `simp [m]` proves this by turning the membership into one
equation per entry and refuting every entry whose name differs. So its proof has a part for each
entry of the list, and every lookup builds such a proof anew.

`mem_step` walks down the list instead. At each entry it tries `List.Mem.head`, and otherwise it
moves to the rest of the list with `List.Mem.tail`. Its proof has one step for each entry before
the one that matches, and the list itself is shared by all the lookups of a proof. This keeps the
proofs small.
-/

public meta section

namespace MinorDecomp.MemStep

open Lean Elab Tactic

/-- `mem_step` proves a goal `x ∈ l`, where `l` unfolds to a list of explicit entries, by stepping
down `l` to the first entry that `x` matches. It fails if no entry matches. -/
syntax (name := memStep) "mem_step" : tactic

@[tactic memStep]
def evalMemStep : Tactic := fun _ => do
  -- A loop, not a recursive tactic, so that a long list does not reach the recursion limit.
  for _ in [0:100000] do
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| first | exact List.Mem.head _ | apply List.Mem.tail))
  throwError "mem_step: the list has too many entries"

end MinorDecomp.MemStep
