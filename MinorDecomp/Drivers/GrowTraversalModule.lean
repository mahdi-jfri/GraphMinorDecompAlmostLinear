module

public import MinorDecomp.Drivers.GrowTraversal
public import MinorDecomp.Drivers.GrowChildModule

/-!
# Linking the Grow traversal

The traversal calls the buffered visitor, which prepares each child,
dispatches to Grow, and clears the child's input block before its sibling.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

def growTraversalModule : Module String :=
  ⟨[("growTraversal", fun i => traverseGrowChildren (i "growTraversal.visit")),
    ("growTraversal.visit", fun i => visitGrowChildInBuffer (i "growTraversal.size")
      (i "growChild.visit")),
    ("growTraversal.size", fun _ => growChildSize)]⟩

theorem growTraversalModule_noRand : growTraversalModule.NoRand := by
  unfold growTraversalModule
  wram_no_rand

/-- Link the child traversal to the recursive entry of Grow. The caller
supplies the entry proof for each child with the facts of that child. -/
theorem growTraversalModule_meets {w capacity : ℕ} {p : Program} {i : String → ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (ht : growTraversalModule.Placed p i) (hc : growChildModule.Placed p i)
    (hd : growDrawingModule.Placed p i)
    (hg : ∀ c, Meets w p (i "grow")
      ((preparedGrowChildCallSpec w (growVisitReady ready cursor c)
        (fun _ h _ ret => cursor (c + 1) h ret)).withCost fun x _ => cost x)) :
    Meets w p (i "growTraversal") ((traverseGrowChildrenSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 40) := by
  have hsize := growChildSize_meets (w := w)
    (ht "growTraversal.size" (fun _ => growChildSize) (by simp [growTraversalModule]))
  refine traverseGrowChildren_meets
    (ht "growTraversal" (fun j => traverseGrowChildren (j "growTraversal.visit"))
      (by simp [growTraversalModule])) ?_
  intro c
  have hv := visitGrowChildInBuffer_meets (capacity := capacity)
    (ht "growTraversal.visit" (fun j => visitGrowChildInBuffer (j "growTraversal.size")
      (j "growChild.visit")) (by simp [growTraversalModule]))
    hsize (growChildModule_visit_meets hc hd (hg c))
  refine hv.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  unfold growVisitAtSpec Spec.withCost
  dsimp only
  rw [mul_assoc]
  exact (Assn.pure_mul_le.mpr fun _ => le_rfl).trans (Assn.le_mul_gc _)

end MinorDecomp
