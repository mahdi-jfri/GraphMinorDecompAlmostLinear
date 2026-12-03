module

public import MinorDecomp.Drivers.GrowOutputCopy

/-!
# The three streams of the decomposition encoding

The saved node order defines the bag and drawing streams. In the edge
stream, each node after the first contributes its parent edge. These
are exactly the streams in the statement's encoding.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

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
