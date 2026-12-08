module

public import MinorDecomp.Wall.FlatTransAlgoAttachPath
import MinorDecomp.Wram.FastArithHook

/-!
# Advancing the recorded path by one edge

The recording program scans a vertex list from left to right. The graph
proof recurses on its first edge and the remaining path. These identities
relate the two descriptions of the parent and child-count array updates.
-/

namespace MinorDecomp.Wall

public section

/-- Recording a nonempty prefix first sets the first child's parent, then
records the remaining edges using the tail of the path. -/
theorem flatPathParents_cons (parents tail : List ℕ) (a j : ℕ) :
    flatPathParents parents (a :: tail) (j + 1) =
      flatPathParents (parents.set (tail.getD 0 0) a) tail j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simpa only [flatPathParents, List.getD_cons_succ] using
      congrArg (fun xs => xs.set (tail.getD (j + 1) 0) (tail.getD j 0)) ih

/-- Recording a nonempty prefix first increments the first parent's child
counter, then records the remaining edges along the tail. -/
theorem flatPathKids_cons (kids tail : List ℕ) (a j : ℕ) :
    flatPathKids kids (a :: tail) (j + 1) =
      flatPathKids (kids.set a (kids.getD a 0 + 1)) tail j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simpa only [flatPathKids, List.getD_cons_succ] using
      congrArg (fun xs => xs.set (tail.getD j 0) (xs.getD (tail.getD j 0) 0 + 1)) ih

end

end MinorDecomp.Wall
