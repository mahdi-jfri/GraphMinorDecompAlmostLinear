module

public import MinorDecomp.Drivers.GrowOutputList
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Copying a saved node to the answer

The bag and tagged drawing go to their respective streams. A nonroot
node also contributes the pair formed by its parent and its number.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- The edge contributed by a node in traversal order. -/
def growParentWords (parent node : ℕ) : List ℕ :=
  if node = 0 then [] else [parent, node]

/-- The three stream cursors used by the final output pass. -/
def growOutputCursor (a bag edge drawing : ℕ) : Assn :=
  (a ↦ bag) * (a + 1 ↦ edge) * (a + 2 ↦ drawing)

/-- Copy one record and advance the three stream cursors. -/
wram_def copyGrowSavedNode (copyP : ℕ) (record, cursor, node) {
  bag := mem[cursor]
  bagStart := record + 5
  bagLen := mem[record] - bagStart
  tmp := copyP(bagStart, bag, bagLen)
  mem[cursor] := bag + bagLen
  draw := mem[cursor + 2]
  drawStart := mem[record + 2]
  drawLen := mem[record + 1] - drawStart
  tmp := copyP(drawStart, draw, drawLen)
  mem[cursor + 2] := draw + drawLen
  if node {
    edge := mem[cursor + 1]
    parent := mem[record + 3]
    mem[edge] := parent
    mem[edge + 1] := node
    mem[cursor + 1] := edge + 2
  }
  next := mem[record + 4]
  return next
}

def copyGrowSavedNodeSpec (w : ℕ) : Spec (GrowSavedNode × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (x, i, nxt, b, e, d) args => ⨆ (a : ℕ),
    let bag := encList x.bag
    let drawing := splitDrawingWords x.drawing
    let edge := growParentWords x.parent i
    ⌜args = [x.address, a, i] ∧ 5 < 2 ^ w ∧ a + 2 < 2 ^ w ∧
      x.address + 5 + bag.length < 2 ^ w ∧ x.drawingAddress + drawing.length < 2 ^ w ∧
      b + bag.length < 2 ^ w ∧ e + edge.length < 2 ^ w ∧ d + drawing.length < 2 ^ w⌝ *
    growSavedBody x * (x.address + 4 ↦ nxt) * growOutputCursor a b e d *
    Assn.list b (List.replicate bag.length 0) *
    Assn.free e edge.length * Assn.list d (List.replicate drawing.length 0)
  post := fun (x, i, nxt, b, e, d) args ret => ⨆ (a : ℕ),
    let bag := encList x.bag
    let drawing := splitDrawingWords x.drawing
    let edge := growParentWords x.parent i
    ⌜args = [x.address, a, i] ∧ ret = nxt⌝ *
    growSavedBody x * (x.address + 4 ↦ nxt) *
    growOutputCursor a (b + bag.length) (e + edge.length) (d + drawing.length) *
    Assn.list b bag * Assn.list e edge * Assn.list d drawing

theorem cursor_split (a b e d : ℕ) :
    growOutputCursor a b e d = (a ↦ b) * (a + 1 ↦ e) * (a + 2 ↦ d) := rfl

private theorem output_pair (e x y : ℕ) :
    Assn.list e [x, y] = (e ↦ x) * (e + 1 ↦ y) := by simp [Assn.list_cons]

/-- One node copy costs linear time in the two record lengths. -/
theorem copyGrowSavedNode_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (copyGrowSavedNode copyP))
    (hc : p.procs[copyP]? = some WordRAM.Std.copy) :
    Meets w p f ((copyGrowSavedNodeSpec w).withCost fun (x, _, _, _, _, _) _ =>
      17 * ((encList x.bag).length + (splitDrawingWords x.drawing).length) + 150) := by
  have hcopy := WordRAM.Std.copy_meets (w := w) hc
  sep_enter ⟨x, i, nxt, b, e, d⟩ with hw ha hbag hdraw hb he hd
  let B := encList x.bag
  let D := splitDrawingWords x.drawing
  have hbody : growSavedBody x =
      (x.address ↦ (x.address + 5 + B.length)) *
      (x.address + 1 ↦ (x.drawingAddress + D.length)) *
      (x.address + 2 ↦ x.drawingAddress) * (x.address + 3 ↦ x.parent) *
      Assn.list (x.address + 5) B * Assn.list x.drawingAddress D := rfl
  sep_apply hbody
  sep_apply cursor_split a b e d
  sep_step
  sep_step
  sep_step
  rw [hbagStart, Nat.add_sub_cancel_left] at hbagLen
  rw [hbagStart, hbagLen]
  sep_step from (B, List.replicate B.length 0)
  sep_step
  sep_step
  sep_step
  sep_step
  rw [Nat.add_sub_cancel_left] at hdrawLen
  rw [hdrawLen]
  sep_step from (D, List.replicate D.length 0)
  sep_step
  sep_step
  · have hi : i ≠ 0 := hcond
    have hE : growParentWords x.parent i = [x.parent, i] := ite_eq_right hi
    have he2 : e + 2 < 2 ^ w := by rw [hE] at he; simpa using he
    rw [hE]
    sep_apply (show Assn.free e ([x.parent, i] : List ℕ).length = (e ↦ 0) * (e + 1 ↦ 0)
      from (output_pair e 0 0))
    iterate 9 sep_step
    sep_apply (output_pair e x.parent i).symm
    sep_apply hbody.symm
    sep_apply (cursor_split a (b + B.length) (e + 2) (d + D.length)).symm
    sep_run
    simp only [hE, List.length_cons, List.length_nil]
    rw [mul_comm ($ _) (growOutputCursor a (b + B.length) (e + 2) (d + D.length))]
    apply Assn.mul_le_mul_of_le le_rfl
    apply Assn.credits_le_gc
    dsimp only [B, D]
    push_cast
    wr_omega
  · have hi : i = 0 := hcond
    subst i
    sep_apply hbody.symm
    sep_apply (cursor_split a (b + B.length) e (d + D.length)).symm
    sep_run
    have hz : growParentWords x.parent 0 = [] := rfl
    simp only [hz, List.length_nil, Assn.list_nil, Nat.add_zero, mul_one]
    sep_entail
    dsimp only [B, D]
    push_cast
    wr_omega

end MinorDecomp
