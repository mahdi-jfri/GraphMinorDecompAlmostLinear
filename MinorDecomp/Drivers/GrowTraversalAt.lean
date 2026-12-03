module

public import MinorDecomp.Drivers.GrowTraversal
public import MinorDecomp.Drivers.GrowNodeSetup
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Calling the Grow loop on a prepared node

The component pass stores its lists at offsets determined by the graph
size and the component count. Compute those addresses and pass them to
the child traversal.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Locate the three bucket arrays and visit each child. -/
wram_def traverseGrowAt (traverseP : ℕ) (n, m, cp, e, ids, count, table, h, context) {
  no := cp + n
  ns := no + n + 1
  bottom := cp + (n + (n + 1) + (m + m) + n + n + 1)
  vo := bottom + (n + n)
  eo := vo + (count + 1 + 1 + n) + (m + m)
  result := traverseP(no, ns, vo, vo + count + 2, eo, eo + count + 2,
    ids, e, count, table, h, context)
  return result
}

def traverseGrowAtSpec (w capacity : ℕ) (ready : ℕ → GrowChildInput → Prop)
    (cursor : ℕ → ℕ → ℕ → Assn) : Spec GrowTraversalInput where
  pre := fun (J, P, L, N, count, lid, labels) args =>
    ⨆ (cp : ℕ) (e : ℕ) (ids : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    ⌜args = [J.n, J.m, cp, e, ids, count, a, h, context] ∧
      cp + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧ h + capacity < 2 ^ w ∧
      (∀ c < count, growChildInputWords (N c).length (pieceVerts L J.n count c).length
        (pieceEdgeIds J L count c).length ≤ capacity) ∧
      (∀ c < count, ready c (bucketPieceGraph J L N count c,
        (N c ++ pieceVerts L J.n count c).map (fun v => labels.getD v 0),
        (N c).length, (pieceVerts L J.n count c).length))⌝ *
    growBucketArrays cp J count L N * Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.list a labels * Assn.free h capacity * cursor 0 h context
  post := fun (J, _, L, N, count, _, labels) args ret =>
    ⨆ (cp : ℕ) (e : ℕ) (ids : ℕ) (a : ℕ) (h : ℕ) (context : ℕ) (lid : List ℕ),
    ⌜args = [J.n, J.m, cp, e, ids, count, a, h, context] ∧ ret < 2 ^ w ∧ lid.length = J.n⌝ *
    growBucketArrays cp J count L N * Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.list a labels * Assn.free h capacity * cursor count h ret

/-- Locating the arrays adds constant cost to the child traversal. -/
theorem traverseGrowAt_meets {w capacity : ℕ} {p : Program} {f traverseP : ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (hp : p.procs[f]? = some (traverseGrowAt traverseP))
    (ht : Meets w p traverseP ((traverseGrowChildrenSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 40)) :
    Meets w p f ((traverseGrowAtSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 160) := by
  sep_enter ⟨J, P, L, N, count, lid, labels⟩ with hspace hJ hcomp hlid hw hlabels ha hcapacity hcap hready
  have hcount : count ≤ J.n := hcomp.2.1
  have hbound :
      cp + growCompSpace J.n J.m + (J.n + J.n) + (count + 1 + 1 + J.n) +
        (J.m + J.m) + count + 2 < 2 ^ w := by
    unfold bucketSpace at hspace
    wr_omega
  have hpack : growBucketArrays cp J count L N =
      Assn.adj (cp + J.n) (cp + J.n + J.n + 1) count N *
      Assn.adj (cp + growCompSpace J.n J.m + (J.n + J.n))
        (cp + growCompSpace J.n J.m + (J.n + J.n) + count + 2)
        (count + 1) (adjOf (vertPairs L J.n count)) *
      Assn.adj (cp + growCompSpace J.n J.m + (J.n + J.n) + (count + 1 + 1 + J.n) + (J.m + J.m))
        (cp + growCompSpace J.n J.m + (J.n + J.n) + (count + 1 + 1 + J.n) +
          (J.m + J.m) + count + 2)
        (count + 1) (adjOf (edgePairs J L count)) := rfl
  sep_apply hpack
  have hboundRaw := hbound
  unfold growCompSpace at hboundRaw
  sep_step
  sep_step
  sep_step
  change bottom = cp + growCompSpace J.n J.m at hbottom
  subst ns
  subst no
  subst bottom
  sep_step
  rw [hvo]
  sep_step
  rw [heo]
  sep_step from (J, P, L, N, count, lid, labels)
  sep_apply hpack.symm
  sep_run

end MinorDecomp
