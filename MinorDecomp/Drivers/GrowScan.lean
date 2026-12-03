module

public import MinorDecomp.Drivers.GrowFrame
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Visiting the children of an emitted Grow node

Recover the child buffers from their context pointer and the bucket
locations from the split header. Then run the traversal on these arrays.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Locate the traversal inputs after emitting the current Grow node. -/
wram_def growScan (traverseP : ℕ) (j, labels, h, count, context) {
  n := mem[j]
  m := mem[j + 1]
  mask := mem[h + 1]
  cp := mask + n + (n + 1 + (m + m) + (m + m))
  input := context - (3 * (n + m) + 2)
  ids := input - n
  result := traverseP(n, m, cp, j + 1 + 1, ids, count, labels, input, context)
  return result
}

def growScanSpec (w capacity mask : ℕ) (ready : ℕ → GrowChildInput → Prop)
    (cursor : ℕ → ℕ → ℕ → Assn) : Spec GrowTraversalInput where
  pre := fun (J, P, L, N, count, lid, labels) args =>
    ⨆ (j : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let cp := mask + J.n + growNodeIncSpace J
    let input := context - capacity
    let ids := input - J.n
    ⌜args = [j, a, h, count, context] ∧ capacity = growChildBufferCapacity J.n J.m ∧
      j + J.encode.length < 2 ^ w ∧ J.n + capacity ≤ context ∧
      cp + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w ∧
      J.IsSimple ∧ IsCompOff J (P : Set ℕ) count L N ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      (∀ c < count, ready c (bucketPieceGraph J L N count c,
        (N c ++ pieceVerts L J.n count c).map (fun v => labels.getD v 0),
        (N c).length, (pieceVerts L J.n count c).length))⌝ *
    Assn.list j J.encode * (h + 1 ↦ mask) * growBucketArrays cp J count L N *
    Assn.list ids lid * Assn.list a labels * Assn.free input capacity * cursor 0 input context
  post := fun (J, _, L, N, count, _, labels) args ret =>
    ⨆ (j : ℕ) (a : ℕ) (h : ℕ) (context : ℕ) (lid : List ℕ),
    let cp := mask + J.n + growNodeIncSpace J
    let input := context - capacity
    let ids := input - J.n
    ⌜args = [j, a, h, count, context] ∧ ret < 2 ^ w ∧ lid.length = J.n⌝ *
    Assn.list j J.encode * (h + 1 ↦ mask) * growBucketArrays cp J count L N *
    Assn.list ids lid * Assn.list a labels * Assn.free input capacity * cursor count input ret

/-- Recovering the input pointers adds only constant cost to the traversal. -/
theorem growScan_meets {w capacity mask : ℕ} {p : Program} {f traverseP : ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (hp : p.procs[f]? = some (growScan traverseP))
    (ht : Meets w p traverseP ((traverseGrowAtSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 160)) :
    Meets w p f ((growScanSpec w capacity mask ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 260) := by
  sep_enter ⟨J, P, L, N, count, lid, labels⟩ with hcap hj hctx hspace hJ hcomp hlid hw
    hlabels ha hready
  let cp := mask + J.n + growNodeIncSpace J
  have hcompSpace : cp + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w := hspace
  have hraw := hcompSpace
  dsimp only [cp, growNodeIncSpace] at hraw
  have hcaps := hctx
  rw [hcap] at hcaps
  unfold growChildBufferCapacity at hcaps
  have hneed (c : ℕ) (hc : c < count) :
      growChildInputWords (N c).length (pieceVerts L J.n count c).length
        (pieceEdgeIds J L count c).length ≤ capacity :=
    hcap.symm ▸ growChildInputWords_le_capacity hcomp hc
  have hj2 : j + 1 + 1 < 2 ^ w := by
    have hlen : 2 ≤ J.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  have hw3 : 3 < 2 ^ w := by
    unfold bucketSpace at hcompSpace
    wr_omega
  sep_apply list_encode_eq j J
  sep_step
  sep_step
  sep_step
  sep_step
  have hcpEq : cp_1 = cp := hcp_1
  rw [hcpEq]
  sep_step
  have hpInput : input = context - capacity := by
    rw [hcap]
    exact hinput
  rw [hpInput]
  sep_step
  rw [hids]
  sep_step from (J, P, L, N, count, lid, labels)
  sep_apply (list_encode_eq j J).symm
  sep_run

end MinorDecomp
