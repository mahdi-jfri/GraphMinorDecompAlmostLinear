module

public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Mapping a local chip back to the torso arena

The independent store used by Lemma 11.4 numbers its edges by indices in a
label array. Before calling the stored split operation, this procedure looks
up the arena label of each edge of the discovered chip. It preserves the
label array and the local edge list and takes linear time in that list.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Gather the arena edge labels at the local chip's indices. -/
wram_def connChipMapEdges (mapP : ℕ) (labelsP, inP, out, n) {
  z := mapP(labelsP, inP, out, n)
  return 0
}

/-- The label array covers every input edge index, and the destination has
one slot per chip edge. The output is the list of their arena labels. -/
def connChipMapEdgesSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (labels, A, D) args => ⨆ (labelsP : ℕ) (inP : ℕ) (out : ℕ),
    ⌜args = [labelsP, inP, out, A.length] ∧ (∀ e ∈ A, e < labels.length) ∧
      D.length = A.length ∧ labelsP + labels.length < 2 ^ w ∧
      inP + A.length < 2 ^ w ∧ out + D.length < 2 ^ w ∧ A.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list labelsP labels * Assn.list inP A * Assn.list out D
  post := fun (labels, A, _) args result => ⨆ (labelsP : ℕ) (inP : ℕ) (out : ℕ),
    ⌜args = [labelsP, inP, out, A.length] ∧ result = 0⌝ *
    Assn.list labelsP labels * Assn.list inP A * Assn.list out (A.map fun e => labels.getD e 0)

/-- The full-list wrapper around the stored label gather costs at most
`65 |C| + 50` steps. -/
theorem connChipMapEdges_meets {w : ℕ} {prog : Program} {f mapP : ℕ}
    (hp : prog.procs[f]? = some (connChipMapEdges mapP))
    (hmap : Meets w prog mapP ((sbdMapGlobListSpec w).withCost fun x _ => 45 * x.2.2.2 + 30)) :
    Meets w prog f ((connChipMapEdgesSpec w).withCost fun x _ => 65 * x.2.1.length + 50) := by
  sep_enter ⟨labels, A, D⟩ with hidx hD hlP hiP hoP hnW hw
  have hindices : ∀ i < A.length, A.getD i 0 < labels.length := by
    intro i hi
    rw [List.getD_eq_getElem A 0 hi]
    exact hidx _ (List.getElem_mem hi)
  sep_step from (labels, A, D, A.length) with hlen hpref
  have htake : outBuf'.take A.length = outBuf' := by
    have hlen' : outBuf'.length = A.length := hlen.trans hD
    rw [← hlen', List.take_length]
  have hout : outBuf' = A.map (fun e => labels.getD e 0) := by
    simpa only [htake, List.take_length] using hpref
  subst outBuf'
  sep_run

end MinorDecomp
