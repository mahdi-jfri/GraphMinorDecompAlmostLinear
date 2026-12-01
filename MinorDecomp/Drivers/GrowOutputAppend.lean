module

public import MinorDecomp.Drivers.GrowRecord
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Appending a node to the Grow output

Number nodes in traversal order. The output stores a list of their
records and counts both streams so the final encoding can place the
bags, tree edges, and drawings at their exact offsets.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- The lengths of the three parts of the accumulated output. -/
structure GrowOutputCounts where
  nodes : ℕ
  bags : ℕ
  drawings : ℕ

/-- The three counts and the address of the last record's link word. -/
def growOutputCounters (state last : ℕ) (counts : GrowOutputCounts) : Assn :=
  (state + 1 ↦ counts.nodes) * (state + 2 ↦ last) *
  (state + 3 ↦ counts.bags) * (state + 4 ↦ counts.drawings)

-- Each copy will use the corresponding difference of the two recorded addresses.
wram_def appendGrowRecord (state, record) {
  node := mem[state + 1]
  last := mem[state + 2]
  bags := mem[state + 3]
  drawings := mem[state + 4]
  bagWords := mem[record] - (record + 5)
  drawingWords := mem[record + 1] - mem[record + 2]
  mem[last] := record
  mem[state + 1] := node + 1
  mem[state + 2] := record + 4
  mem[state + 3] := bags + bagWords
  mem[state + 4] := drawings + drawingWords
  return node
}

def appendGrowRecordSpec (w : ℕ) :
    Spec (GrowOutputCounts × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (counts, last, parent, drawing, bag, words) args => ⨆ (state : ℕ) (out : ℕ),
    ⌜args = [state, out] ∧ state + 4 < 2 ^ w ∧ out + 5 < 2 ^ w ∧
      counts.nodes + 1 < 2 ^ w ∧ counts.bags + bag.length < 2 ^ w ∧
      counts.drawings + words.length < 2 ^ w⌝ *
    growOutputCounters state last counts * (last ↦ 0) * growRecordMemory out parent drawing 0 bag words
  post := fun (counts, last, parent, drawing, bag, words) args ret => ⨆ (state : ℕ) (out : ℕ),
    ⌜args = [state, out] ∧ ret = counts.nodes⌝ *
    growOutputCounters state (out + 4)
      ⟨counts.nodes + 1, counts.bags + bag.length, counts.drawings + words.length⟩ *
    (last ↦ out) * growRecordMemory out parent drawing 0 bag words

/-- Updating the list and the counters takes constant time per Grow call. -/
theorem appendGrowRecord_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some appendGrowRecord) :
    Meets w p f ((appendGrowRecordSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨counts, last, parent, drawing, bag, words⟩ with hstate hout hn hb hd
  have hmem := show growRecordMemory out parent drawing 0 bag words =
      (out ↦ (out + 5 + bag.length)) * (out + 1 ↦ (drawing + words.length)) *
      (out + 2 ↦ drawing) * (out + 3 ↦ parent) * (out + 4 ↦ 0) *
      Assn.list (out + 5) bag * Assn.list drawing words from rfl
  unfold growOutputCounters
  sep_apply hmem
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  rw [Nat.add_sub_cancel_left] at hbagWords
  rw [hbagWords]
  sep_step
  rw [Nat.add_sub_cancel_left] at hdrawingWords
  rw [hdrawingWords]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply hmem.symm
  have hc : growOutputCounters state (out + 4)
      ⟨counts.nodes + 1, counts.bags + bag.length, counts.drawings + words.length⟩ =
    (state + 1 ↦ counts.nodes + 1) * (state + 2 ↦ (out + 4)) *
    (state + 3 ↦ counts.bags + bag.length) * (state + 4 ↦ counts.drawings + words.length) := rfl
  sep_apply hc.symm
  sep_run

end MinorDecomp
