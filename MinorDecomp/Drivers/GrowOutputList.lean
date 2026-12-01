module

public import MinorDecomp.Drivers.GrowOutputAppend

/-!
# The list of saved Grow nodes

Each node records its bag, tagged drawing, and parent number. The links
connect these records in the order in which Grow visits the nodes.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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

end MinorDecomp
