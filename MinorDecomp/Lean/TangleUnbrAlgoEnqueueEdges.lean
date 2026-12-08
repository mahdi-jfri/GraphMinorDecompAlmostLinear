module

public import MinorDecomp.Lean.TangleUnbrAlgoPairQueue
import MinorDecomp.Wram.FastArithHook

/-!
# Enqueuing a torso's edges in Korhonen's Lemma 11.4

Initially the queue contains every edge of the one torso. After chipping, the
algorithm enqueues every edge of the new torso and the newly introduced edge
of the old torso. This routine appends the pairs `(t,e)` for a stored edge list,
using the two standard coordinate queues.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Append the pairs for all edges of one torso. -/
wram_def connChipEnqueueEdges (pushP : ℕ) (nodeQ, edgeQ, t, a, n) {
  for i in 0 .. n {
    e := mem[a + i]
    z := pushP(nodeQ, edgeQ, t, e)
  }
  return 0
}

/-- Queue all edges in the input list, preserving that list and its order. -/
def connChipEnqueueEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ) where
  pre := fun (cap, hd, Q, t, E) args => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (a : ℕ),
    ⌜args = [nodeQ, edgeQ, t, a, E.length] ∧ hd + Q.length + E.length ≤ cap ∧ 1 < 2 ^ w⌝ *
    Assn.queue nodeQ cap hd (Q.map Prod.fst) * Assn.queue edgeQ cap hd (Q.map Prod.snd) *
    Assn.list a E
  post := fun (cap, hd, Q, t, E) args r => ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (a : ℕ),
    ⌜args = [nodeQ, edgeQ, t, a, E.length] ∧ r = 0⌝ *
    Assn.queue nodeQ cap hd ((Q ++ E.map (fun e => (t,e))).map Prod.fst) *
    Assn.queue edgeQ cap hd ((Q ++ E.map (fun e => (t,e))).map Prod.snd) * Assn.list a E

/-- Enqueuing a torso's edges costs at most `110 |E| + 30`. -/
theorem connChipEnqueueEdges_meets {w : ℕ} {prog : Program} {f pushP : ℕ}
    (hp : prog.procs[f]? = some (connChipEnqueueEdges pushP))
    (hpush : Meets w prog pushP (connChipEnqueueSpec.withCost fun _ _ => 70)) :
    Meets w prog f ((connChipEnqueueEdgesSpec w).withCost fun x _ => 110 * x.2.2.2.2.length + 30) := by
  sep_enter ⟨cap, hd, Q, t, E⟩ with hcap hw
  sep_for (fun i (temps : ℕ × ℕ) => ⟨[nodeQ, edgeQ, t, a, E.length, i, temps.1, temps.2],
      i ≤ E.length, 95 * (E.length - i) + 5,
      [Assn.queue nodeQ cap hd ((Q ++ (E.take i).map (fun e => (t,e))).map Prod.fst),
       Assn.queue edgeQ cap hd ((Q ++ (E.take i).map (fun e => (t,e))).map Prod.snd),
       Assn.list a E]⟩) with ⟨e0, z0⟩
  · have hget : E[i]'hhi = E.getD i 0 := (List.getD_eq_getElem E 0 hhi).symm
    have hroom : hd + (Q ++ (E.take i).map (fun e => (t,e))).length < cap := by
      simp only [List.length_append, List.length_map, List.length_take]
      wr_omega
    have hnext : Q ++ (E.take (i + 1)).map (fun e => (t,e)) =
        (Q ++ (E.take i).map (fun e => (t,e))) ++ [(t, E.getD i 0)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.map_append, List.map_singleton, List.append_assoc, hget]
    sep_step
    sep_step from (cap, hd, Q ++ (E.take i).map (fun e => (t,e)))
    rw [hnext]
    all_goals simp only [hget]
  · simp only [List.take_length]
    sep_run


end MinorDecomp
