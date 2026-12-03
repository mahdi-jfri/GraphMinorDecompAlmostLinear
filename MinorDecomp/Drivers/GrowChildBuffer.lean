module

public import MinorDecomp.Drivers.GrowChildRun
public import MinorDecomp.Drivers.GrowChildSize
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Visiting a Grow child in a shared buffer

The exact occupied prefix is computed from the bucket offsets. After
the visit clears that prefix, the complete buffer is free again.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Visit one bucket using the prefix of a caller-owned buffer. -/
wram_def visitGrowChildInBuffer (sizeP visitP : ℕ)
    (no, ns, vo, vs, eo, es, ids, e, c, table, h, context) {
  size := sizeP(no, vo, eo, c)
  result := visitP(no, ns, vo, vs, eo, es, ids, e, c, table, h, context, size)
  return result
}

def visitGrowChildInBufferSpec (w capacity : ℕ)
    (before : GrowChildInput → ℕ → ℕ → Assn) (after : GrowChildInput → ℕ → ℕ → ℕ → Assn) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid, labels) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h, context] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      growChildInputWords b u m ≤ capacity ∧ h + capacity < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h capacity * before (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0), b, u) h context
  post := fun (J, _, L, N, count, c, lid, labels) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h, context] ∧ ret < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 b) (V c) b u) *
    Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h capacity * after (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0), b, u) h context ret

/-- Reading the input size and reusing the buffer adds constant time per child. -/
theorem visitGrowChildInBuffer_meets {w capacity : ℕ} {p : Program} {f sizeP visitP : ℕ}
    {before : GrowChildInput → ℕ → ℕ → Assn} {after : GrowChildInput → ℕ → ℕ → ℕ → Assn}
    {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (visitGrowChildInBuffer sizeP visitP))
    (hs : Meets w p sizeP ((growChildSizeSpec w).withCost fun _ _ => 150))
    (hv : Meets w p visitP ((visitBucketGrowChildSpec w before after).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ =>
        let V := pieceVerts L J.n count c
        let b := (N c).length
        let u := V.length
        let m := (pieceEdgeIds J L count c).length
        136 * (b + u) + 80 * m + 1280 + 14 * growChildInputWords b u m +
          cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u))) :
    Meets w p f ((visitGrowChildInBufferSpec w capacity before after).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ =>
        let V := pieceVerts L J.n count c
        let b := (N c).length
        let u := V.length
        let m := (pieceEdgeIds J L count c).length
        136 * (b + u) + 80 * m + 1560 + 14 * growChildInputWords b u m +
          cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u)) := by
  sep_enter ⟨J, P, L, N, count, c, lid, labels⟩ with hJ hcomp hc hlid hw hlabels ha hcap hspace
  let V := pieceVerts L J.n count
  let E := adjOf (edgePairs J L count)
  wr_set need := growChildInputWords (N c).length (pieceVerts L J.n count c).length
    (pieceEdgeIds J L count c).length with hneed
  have hfit : h + need < 2 ^ w := by
    change need ≤ capacity at hcap
    wr_omega
  have hsizefit : need < 2 ^ w := by wr_omega
  -- unfold `need` for the size-query precondition
  have hsizefit' : growChildInputWords (N c).length (V c).length (E c).length < 2 ^ w := hsizefit
  have hsplit : capacity = need + (capacity - need) := by
    change need ≤ capacity at hcap
    wr_omega
  sep_apply (adj_eq no ns count N).symm
  sep_apply (adj_eq vo vs (count + 1) V).symm
  sep_apply (adj_eq eo es (count + 1) E).symm
  sep_step from (N, V, E, count, c)
  rw [hsize]
  sep_apply adj_eq no ns count N
  sep_apply adj_eq vo vs (count + 1) V
  sep_apply adj_eq eo es (count + 1) E
  sep_apply (congrArg (Assn.free h) hsplit)
  sep_apply Assn.free_add' h need (capacity - need)
  rw [hneed]
  sep_step from (J, P, L, N, count, c, lid, labels)
  rw [← hneed]
  sep_apply (Assn.free_add' h need (capacity - need)).symm
  sep_apply (congrArg (Assn.free h) hsplit.symm)
  sep_run

end MinorDecomp
