module

public import MinorDecomp.Drivers.GrowRecord
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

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

/-- The contents and addresses of one saved output node. -/
structure GrowSavedNode where
  address : ℕ
  parent : ℕ
  drawingAddress : ℕ
  bag : List ℕ
  drawing : Option AlmostEmbedding

/-- The saved node, with the link word factored out for appending. -/
def growSavedBody (x : GrowSavedNode) : Assn :=
  let a := x.address
  let bag := encList x.bag
  let drawing := splitDrawingWords x.drawing
  (a ↦ (a + 5 + bag.length)) * (a + 1 ↦ (x.drawingAddress + drawing.length)) *
    (a + 2 ↦ x.drawingAddress) * (a + 3 ↦ x.parent) *
    Assn.list (a + 5) bag * Assn.list x.drawingAddress drawing

theorem growSavedBody_link (x : GrowSavedNode) (next : ℕ) :
    growSavedBody x * (x.address + 4 ↦ next) =
      growRecordMemory x.address x.parent x.drawingAddress next (encList x.bag)
        (splitDrawingWords x.drawing) := by
  unfold growSavedBody growRecordMemory
  dsimp only
  ac_rfl

/-- The initialized pointer cells and visited nodes, up to the last link. -/
def growSavedPrefix (head : ℕ) : List GrowSavedNode → Assn
  | [] => 1
  | x :: xs => (head ↦ x.address) * growSavedBody x * growSavedPrefix (x.address + 4) xs

/-- The address where the next node's pointer will be written. -/
def growSavedLast (head : ℕ) : List GrowSavedNode → ℕ
  | [] => head
  | x :: xs => growSavedLast (x.address + 4) xs

theorem growSavedPrefix_append (head : ℕ) (xs ys : List GrowSavedNode) :
    growSavedPrefix head (xs ++ ys) =
      growSavedPrefix head xs * growSavedPrefix (growSavedLast head xs) ys := by
  induction xs generalizing head with
  | nil => simp [growSavedPrefix, growSavedLast]
  | cons x xs ih => simp [growSavedPrefix, growSavedLast, ih, mul_assoc]

theorem growSavedLast_snoc (head : ℕ) (xs : List GrowSavedNode) (y : GrowSavedNode) :
    growSavedLast head (xs ++ [y]) = y.address + 4 := by
  induction xs generalizing head with
  | nil => rfl
  | cons x xs ih => exact ih (x.address + 4)

/-- The current node count and the sizes of the two output streams. -/
def growSavedCounts (xs : List GrowSavedNode) : GrowOutputCounts :=
  ⟨xs.length, (xs.map fun x => (encList x.bag).length).sum,
    (xs.map fun x => (splitDrawingWords x.drawing).length).sum⟩

theorem growSavedCounts_snoc (xs : List GrowSavedNode) (y : GrowSavedNode) :
    growSavedCounts (xs ++ [y]) =
      ⟨(growSavedCounts xs).nodes + 1, (growSavedCounts xs).bags + (encList y.bag).length,
        (growSavedCounts xs).drawings + (splitDrawingWords y.drawing).length⟩ := by
  simp [growSavedCounts]

/-- Append the node after the old final link. The new link remains zero. -/
theorem growSavedPrefix_snoc (head : ℕ) (xs : List GrowSavedNode) (y : GrowSavedNode) :
    growSavedPrefix head xs * (growSavedLast head xs ↦ y.address) *
      growRecordMemory y.address y.parent y.drawingAddress 0 (encList y.bag)
        (splitDrawingWords y.drawing) =
      growSavedPrefix head (xs ++ [y]) * (growSavedLast head (xs ++ [y]) ↦ 0) := by
  rw [← growSavedBody_link, growSavedPrefix_append, growSavedLast_snoc]
  simp [growSavedPrefix, mul_assoc]

/-- The record address stored in a list's first link. -/
def growSavedHead : List GrowSavedNode → ℕ
  | [] => 0
  | x :: _ => x.address

/-- Saved records, each owning its own link to the following record. -/
def growSavedRecords : List GrowSavedNode → Assn
  | [] => 1
  | x :: xs => growSavedBody x * (x.address + 4 ↦ growSavedHead xs) * growSavedRecords xs

/-- Block ownership for saved records (independent of link values). -/
def growSavedBlocks : List GrowSavedNode → Assn
  | [] => 1
  | x :: xs => growSavedBody x * Assn.block (x.address + 4) 1 * growSavedBlocks xs

theorem growSavedBlocks_append (xs ys : List GrowSavedNode) :
    growSavedBlocks (xs ++ ys) = growSavedBlocks xs * growSavedBlocks ys := by
  induction xs with
  | nil => simp [growSavedBlocks]
  | cons x xs ih => simp [growSavedBlocks, ih, mul_assoc]

/-- The output reader starts from the head link and owns each record it follows. -/
theorem growSavedPrefix_close (head : ℕ) (xs : List GrowSavedNode) :
    growSavedPrefix head xs * (growSavedLast head xs ↦ 0) =
      (head ↦ growSavedHead xs) * growSavedRecords xs := by
  induction xs generalizing head with
  | nil => simp [growSavedPrefix, growSavedLast, growSavedHead, growSavedRecords]
  | cons x xs ih =>
    simp only [growSavedPrefix, growSavedLast, growSavedHead, growSavedRecords]
    rw [mul_assoc, ih]
    simp only [mul_assoc]
    rfl

/-- The tree and drawings read from the saved records. The first node is
the root, so only later nodes contribute a parent edge. -/
def growSavedDecomposition (xs : List GrowSavedNode) : Decomposition :=
  ⟨⟨xs.map GrowSavedNode.bag, (xs.zipIdx.drop 1).map fun (x, i) => (x.parent, i)⟩,
    xs.map GrowSavedNode.drawing⟩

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

def growBagStream (xs : List GrowSavedNode) : List ℕ :=
  xs.flatMap fun x => encList x.bag

def growDrawingStream (xs : List GrowSavedNode) : List ℕ :=
  xs.flatMap fun x => splitDrawingWords x.drawing

def growEdgeStream (i : ℕ) : List GrowSavedNode → List ℕ
  | [] => []
  | x :: xs => growParentWords x.parent i ++ growEdgeStream (i + 1) xs

theorem growBagStream_length (xs : List GrowSavedNode) :
    (growBagStream xs).length = (growSavedCounts xs).bags := by
  simp [growBagStream, growSavedCounts, List.length_flatMap]

theorem growDrawingStream_length (xs : List GrowSavedNode) :
    (growDrawingStream xs).length = (growSavedCounts xs).drawings := by
  simp [growDrawingStream, growSavedCounts, List.length_flatMap]

private theorem growEdgeStream_eq_of_pos (i : ℕ) (xs : List GrowSavedNode) (hi : 0 < i) :
    growEdgeStream i xs = edgeCells ((xs.zipIdx i).map fun (x, j) => (x.parent, j)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have hi' : 0 < i + 1 := by wr_omega
    rw [growEdgeStream, List.zipIdx_cons]
    simp only [growParentWords, Nat.ne_of_gt hi, ite_false, List.map_cons, edgeCells,
      List.flatMap_cons]
    congr 1
    exact ih (i + 1) hi'

theorem growEdgeStream_eq (xs : List GrowSavedNode) :
    growEdgeStream 0 xs = edgeCells (growSavedDecomposition xs).td.treeEdges := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change growEdgeStream 0 (x :: xs) =
      edgeCells ((((x :: xs).zipIdx 0).drop 1).map fun (x, i) => (x.parent, i))
    rw [growEdgeStream, List.zipIdx_cons]
    simp only [growParentWords, ite_true, List.nil_append, List.drop_succ_cons, List.drop_zero]
    exact growEdgeStream_eq_of_pos 1 _ (by decide)

/-- The edges written for a nonempty tree number one fewer than the bags. -/
theorem growSavedTreeEdges_length (xs : List GrowSavedNode) :
    (growSavedDecomposition xs).td.treeEdges.length = xs.length - 1 := by
  simp [growSavedDecomposition]

private theorem growDrawingStream_flatMap (xs : List GrowSavedNode) :
    growDrawingStream xs =
      (xs.map GrowSavedNode.drawing).flatMap (fun | none => [0] | some A => 1 :: A.encode) := by
  unfold growDrawingStream
  rw [List.flatMap_map]
  congr 1
  funext x
  cases x.drawing <;> rfl

/-- The exact output order for the decomposition branch of Theorem 2.1. -/
theorem growSavedDecomposition_words (xs : List GrowSavedNode) :
    1 :: (growSavedDecomposition xs).encode =
      [1, xs.length] ++ growBagStream xs ++ [xs.length - 1] ++
        growEdgeStream 0 xs ++ [xs.length] ++ growDrawingStream xs := by
  rw [growEdgeStream_eq, growDrawingStream_flatMap]
  change
    1 :: (encLists (xs.map GrowSavedNode.bag) ++
      encPairs (growSavedDecomposition xs).td.treeEdges) ++
      (xs.map GrowSavedNode.drawing).length ::
        (xs.map GrowSavedNode.drawing).flatMap (fun | none => [0] | some A => 1 :: A.encode) = _
  simp only [encLists, encPairs, List.length_map, List.flatMap_map, growBagStream, edgeCells,
    growSavedTreeEdges_length, List.cons_append, List.nil_append, List.append_assoc]

end MinorDecomp
