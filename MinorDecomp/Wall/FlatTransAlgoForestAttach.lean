module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Recording an edge in the jump-search forest

The maximal-forest argument in GSW Theorem 6.3 (arXiv:2504.02532v1, Section 6.1)
adds paths to a subcubic forest. This file records one new parent edge and
increments the parent's number of children. The edge number comes from the
original graph, so a later path extraction can retain its original edge copies.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Record one new forest child edge in the forest arrays. -/
wram_def flatForestAttach (fp, kids, n, child, parent) {
  mem[fp + child] := parent
  count := mem[kids + parent]
  mem[kids + parent] := count + 1
  return 0
}

/-- Record exactly the parent of the new forest child, and increment
only the parent's child count. The count before the call is at most
two so adding the edge keeps the parent's child count at most three. -/
def flatForestAttachSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (forestPar, kids, child, parent) args =>
    ⨆ (fp : ℕ) (kp : ℕ),
    ⌜args = [fp, kp, kids.length, child, parent] ∧
      child < kids.length ∧ parent < kids.length ∧
      forestPar.length = kids.length ∧
      kids.getD parent 0 ≤ 2 ∧ 3 < 2 ^ w⌝ *
    Assn.list fp forestPar * Assn.list kp kids
  post := fun (forestPar, kids, child, parent) args v =>
    ⨆ (fp : ℕ) (kp : ℕ),
    ⌜args = [fp, kp, kids.length, child, parent] ∧ v = 0⌝ *
    Assn.list fp (forestPar.set child parent) *
    Assn.list kp (kids.set parent (kids.getD parent 0 + 1))

/-- Recording a new forest child edge takes at most 60 steps. -/
theorem flatForestAttach_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatForestAttach) :
    Meets w p f ((flatForestAttachSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨forestPar, kids, child, parent⟩ with
    hchild hparent hparLen hcount hw
  have hget := List.getD_eq_getElem kids 0 hparent
  sep_run

/-- The forest-edge update is deterministic. -/
theorem flatForestAttach_noRand : flatForestAttach.NoRand := by
  simp [flatForestAttach, Stmt.NoRand]

end

end MinorDecomp.Wall
