module

public import MinorDecomp.Lean.TangleUnbrAlgoPairQueue
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the queue front in Korhonen's Lemma 11.4

The chipping branch keeps the front pair in the queue. The standard queue
library provides removal but no read-only front operation, so this procedure
reads the two coordinate queues in their standard layout and preserves them.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Read the front pair without removing it. -/
wram_def connChipFront (nodeQ, edgeQ, out) {
  nodeHead := mem[nodeQ]
  edgeHead := mem[edgeQ]
  t := mem[nodeQ + 2 + nodeHead]
  e := mem[edgeQ + 2 + edgeHead]
  mem[out] := t
  mem[out + 1] := e
  return 0
}

/-- Claim 2 of Lemma 11.4 uses the front pair without discarding it before a
chip is found. The two standard queues keep the same contents and head. -/
def connChipFrontSpec : Spec (ℕ × ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (cap, hd, pair, Q) args => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (out : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [nodeQ, edgeQ, out]⌝ *
    Assn.queue nodeQ cap hd ((pair :: Q).map Prod.fst) *
    Assn.queue edgeQ cap hd ((pair :: Q).map Prod.snd) * (out ↦ a) * (out + 1 ↦ b)
  post := fun (cap, hd, pair, Q) args r => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (out : ℕ),
    ⌜args = [nodeQ, edgeQ, out] ∧ r = 0⌝ *
    Assn.queue nodeQ cap hd ((pair :: Q).map Prod.fst) *
    Assn.queue edgeQ cap hd ((pair :: Q).map Prod.snd) *
    (out ↦ pair.1) * (out + 1 ↦ pair.2)

/-- Reading the two coordinate fronts costs at most eighty steps. -/
theorem connChipFront_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipFront) :
    Meets w prog f (connChipFrontSpec.withCost fun _ _ => 80) := by
  sep_enter ⟨cap, hd, pair, Q⟩
  sep_apply Assn.queue_eq nodeQ cap hd ((pair :: Q).map Prod.fst)
  sep_apply Assn.queue_eq edgeQ cap hd ((pair :: Q).map Prod.snd)
  sep_run
  change t = pair.1 at ht
  change e = pair.2 at he
  subst t
  subst e
  simp only [Assn.queue]
  sep_entail

end MinorDecomp
