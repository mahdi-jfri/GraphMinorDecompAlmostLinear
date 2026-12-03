module

public import MinorDecomp.Drivers.GrowCentreWords
public import MinorDecomp.Drivers.GrowSplitDrawing
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Emitting a Grow node

The bag and embedding streams have separate cursors, as required by the
decomposition encoding. Write the current node to both streams.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

wram_def emitGrowNode (bagP drawingP : ℕ) (table, mask, n, bag, split, len, drawing, cursors) {
  nextBag := bagP(table, mask, n, bag)
  nextDrawing := drawingP(table, split, drawing, len)
  mem[cursors] := nextBag
  mem[cursors + 1] := nextDrawing
  return 0
}

def emitGrowNodeSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding × List ℕ) where
  pre := fun (labels, marks, K, edges, E, old) args =>
    ⨆ (a : ℕ) (m : ℕ) (b : ℕ) (s : ℕ) (d : ℕ) (c : ℕ)
      (oldCount : ℕ) (oldBag : ℕ) (oldDrawing : ℕ),
    ⌜args = [a, m, marks.length, b, s, (splitWords K edges E).length, d, c] ∧
      2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧ marks.length ≤ labels.length ∧
      b + 1 + marks.length < 2 ^ w ∧ s + (splitWords K edges E).length < 2 ^ w ∧
      d + old.length < 2 ^ w ∧ old.length = (splitDrawingWords E).length ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ A ∈ E, (∀ v ∈ A.apex, v < labels.length) ∧
        (∀ x v, A.map.lab x = some v → v < labels.length) ∧
        (∀ W ∈ A.vortices, W.labelsFit labels.length))⌝ *
    Assn.list a labels * Assn.list m marks * (b ↦ oldCount) *
    Assn.list (b + 1) (List.replicate marks.length 0) *
    Assn.list s (splitWords K edges E) * Assn.list d old *
    (c ↦ oldBag) * ((c + 1) ↦ oldDrawing)
  post := fun (labels, marks, K, edges, E, _) args ret =>
    ⨆ (a : ℕ) (m : ℕ) (b : ℕ) (s : ℕ) (d : ℕ) (c : ℕ),
    let xs := growCentreVertices marks
    let g := fun v => labels.getD v 0
    let E' := E.map fun A => A.relabel g
    ⌜args = [a, m, marks.length, b, s, (splitWords K edges E).length, d, c] ∧ ret = 0⌝ *
    Assn.list a labels * Assn.list m marks * Assn.list b (encList (xs.map g)) *
    Assn.block (b + 1 + xs.length) (marks.length - xs.length) *
    Assn.list s (splitWords K edges E') * Assn.list d (splitDrawingWords E') *
    (c ↦ (b + 1 + xs.length)) * ((c + 1) ↦ (d + (splitDrawingWords E).length))

/-- The centre bag and its tagged drawing are written with linear credits. -/
theorem emitGrowNode_meets {w : ℕ} {p : Program} {f bagP drawingP : ℕ}
    (hp : p.procs[f]? = some (emitGrowNode bagP drawingP))
    (hb : Meets w p bagP ((emitGrowCentreSpec w).withCost fun x _ => 90 * x.2.length + 120))
    (hd : Meets w p drawingP ((emitSplitDrawingSpec w).withCost
      fun x _ => 427 * (splitDrawingWords x.2.2.2.1).length + 420)) :
    Meets w p f ((emitGrowNodeSpec w).withCost
      fun x _ => 90 * x.2.1.length + 427 * (splitDrawingWords x.2.2.2.2.1).length + 580) := by
  sep_enter ⟨labels, marks, K, edges, E, old⟩ with hw ha hn hbag hs hout hlen hvals hlabels
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hlenFit : (splitWords K edges E).length < 2 ^ w := by wr_omega
  have hxs : (growCentreVertices marks).length ≤ marks.length :=
    Wram.subOrigV_length_le _ _
  sep_step from (labels, marks)
  sep_step from (labels, K, edges, E, old)
  have hnextBagFit : nextBag < 2 ^ w := by wr_omega
  have hnextDrawingFit : nextDrawing < 2 ^ w := by wr_omega
  rw [hnextBag, hnextDrawing]
  sep_run

/-- Write the child node and the tree edge from its parent to its root. -/
wram_def emitGrowChildNode (nodeP : ℕ)
    (table, mask, n, bag, split, len, drawing, cursors, edge, parent, child) {
  tmp := nodeP(table, mask, n, bag, split, len, drawing, cursors)
  mem[edge] := parent
  mem[edge + 1] := child
  return edge + 2
}

end MinorDecomp
