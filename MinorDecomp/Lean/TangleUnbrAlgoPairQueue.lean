module

public import WordRAM.Std.Stack
import MinorDecomp.Wram.FastArithHook

/-!
# The queue of torso-edge pairs in Korhonen's Lemma 11.4

Section 11 of arXiv:2411.02658v1 keeps pairs `(t,e)` in a queue, allowing stale
entries until they reach the front. Two standard word queues hold the node and
edge coordinates with the same head index. Keeping coordinates in separate
words avoids encoding their product in one machine word. Each operation below
calls the standard queue operations and preserves alignment of the coordinates.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Enqueue the torso and edge in their two coordinate queues. -/
wram_def connChipEnqueue (enqueueP : ℕ) (nodeQ, edgeQ, t, e) {
  z := enqueueP(nodeQ, t)
  z := enqueueP(edgeQ, e)
  return 0
}

/-- Add one pair to the queue of Lemma 11.4, without requiring the pair to be
valid in the current decomposition. The capacity bounds total insertions. -/
def connChipEnqueueSpec : Spec (ℕ × ℕ × List (ℕ × ℕ)) where
  pre := fun (cap, hd, Q) args => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (t : ℕ) (e : ℕ),
    ⌜args = [nodeQ, edgeQ, t, e] ∧ hd + Q.length < cap⌝ *
    Assn.queue nodeQ cap hd (Q.map Prod.fst) * Assn.queue edgeQ cap hd (Q.map Prod.snd)
  post := fun (cap, hd, Q) args r => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (t : ℕ) (e : ℕ),
    ⌜args = [nodeQ, edgeQ, t, e] ∧ r = 0⌝ *
    Assn.queue nodeQ cap hd ((Q ++ [(t,e)]).map Prod.fst) *
    Assn.queue edgeQ cap hd ((Q ++ [(t,e)]).map Prod.snd)

/-- Inserting a pair costs at most 70 steps. -/
theorem connChipEnqueue_meets {w : ℕ} {prog : Program} {f enqueueP : ℕ}
    (hp : prog.procs[f]? = some (connChipEnqueue enqueueP))
    (he : Meets w prog enqueueP (enqueueSpec.withCost fun _ _ => 24)) :
    Meets w prog f (connChipEnqueueSpec.withCost fun _ _ => 70) := by
  sep_enter ⟨cap, hd, Q⟩ with hcap
  sep_step from (cap, hd, Q.map Prod.fst)
  sep_step from (cap, hd, Q.map Prod.snd)
  simp only [Spec.withCost, connChipEnqueueSpec, List.map_append, List.map_singleton]
  sep_run

/-- Read the first pair into two output cells, and remove it from both queues. -/
wram_def connChipDequeue (dequeueP : ℕ) (nodeQ, edgeQ, out) {
  t := dequeueP(nodeQ)
  e := dequeueP(edgeQ)
  mem[out] := t
  mem[out + 1] := e
  return 0
}

/-- Remove one pair, preserving alignment and returning its two coordinates. -/
def connChipDequeueSpec : Spec (ℕ × ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (cap, hd, pair, Q) args => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (out : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [nodeQ, edgeQ, out]⌝ *
    Assn.queue nodeQ cap hd ((pair :: Q).map Prod.fst) *
    Assn.queue edgeQ cap hd ((pair :: Q).map Prod.snd) * (out ↦ a) * (out + 1 ↦ b)
  post := fun (cap, hd, pair, Q) args r => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (out : ℕ),
    ⌜args = [nodeQ, edgeQ, out] ∧ r = 0⌝ *
    Assn.queue nodeQ cap (hd + 1) (Q.map Prod.fst) *
    Assn.queue edgeQ cap (hd + 1) (Q.map Prod.snd) * (out ↦ pair.1) * (out + 1 ↦ pair.2)

/-- Removing a pair costs at most 70 steps. -/
theorem connChipDequeue_meets {w : ℕ} {prog : Program} {f dequeueP : ℕ}
    (hp : prog.procs[f]? = some (connChipDequeue dequeueP))
    (hdq : Meets w prog dequeueP (dequeueSpec.withCost fun _ _ => 17)) :
    Meets w prog f (connChipDequeueSpec.withCost fun _ _ => 70) := by
  sep_enter ⟨cap, hd, pair, Q⟩
  simp only [List.map_cons]
  sep_step from (cap, hd, pair.1, Q.map Prod.fst)
  sep_step from (cap, hd, pair.2, Q.map Prod.snd)
  sep_run

end MinorDecomp
