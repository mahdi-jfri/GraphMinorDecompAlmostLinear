module

public import MinorDecomp.Drivers.GrowChildRun
public import MinorDecomp.Drivers.GrowChildPrepare
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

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

/-- Visit all buckets using the same child-input workspace. -/
wram_def traverseGrowChildren (visitP : ℕ)
    (no, ns, vo, vs, eo, es, ids, e, count, table, h, context) {
  for c in 0 .. count {
    context := visitP(no, ns, vo, vs, eo, es, ids, e, c, table, h, context)
  }
  return context
}

abbrev GrowTraversalInput :=
  Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × List ℕ × List ℕ

abbrev GrowVisitInput :=
  Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ

/-- Cost of one visit, including preparation and clearing. -/
def growVisitCost (cost : Graph × List ℕ × ℕ × ℕ → ℕ)
    (J : Graph) (L : List ℕ) (N : ℕ → List ℕ) (count c : ℕ) (labels : List ℕ) : ℕ :=
  let V := pieceVerts L J.n count c
  let b := (N c).length
  let u := V.length
  let m := (pieceEdgeIds J L count c).length
  136 * (b + u) + 80 * m + 1560 + 14 * growChildInputWords b u m +
    cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u)

/-- A child call receives its own facts together with the incoming cursor. -/
def growVisitReady (ready : ℕ → GrowChildInput → Prop) (cursor : ℕ → ℕ → ℕ → Assn)
    (i : ℕ) (child : GrowChildInput) (h context : ℕ) : Assn :=
  ⌜ready i child⌝ * cursor i h context

/-- The visit at a fixed position advances the assertion for the cursor. -/
def growVisitAtSpec (w capacity i : ℕ) (ready : ℕ → GrowChildInput → Prop) (cursor : ℕ → ℕ → ℕ → Assn) :
    Spec GrowVisitInput :=
  let s := visitGrowChildInBufferSpec w capacity (growVisitReady ready cursor i) (fun _ h _ ret => cursor (i + 1) h ret)
  { pre := fun x args => ⌜x.2.2.2.2.2.1 = i⌝ * s.pre x args
    post := s.post }

def traverseGrowChildrenSpec (w capacity : ℕ) (ready : ℕ → GrowChildInput → Prop) (cursor : ℕ → ℕ → ℕ → Assn) :
    Spec GrowTraversalInput where
  pre := fun (J, P, L, N, count, lid, labels) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let V := pieceVerts L J.n count
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, count, a, h, context] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧ h + capacity < 2 ^ w ∧
      (∀ c < count, growChildInputWords (N c).length (V c).length
        (pieceEdgeIds J L count c).length ≤ capacity) ∧
      (∀ c < count, ready c
        (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0),
          (N c).length, (V c).length))⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h capacity * cursor 0 h context
  post := fun (J, _, L, N, count, _, labels) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ) (context : ℕ) (lid : List ℕ),
    let V := pieceVerts L J.n count
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, count, a, h, context] ∧
      ret < 2 ^ w ∧ lid.length = J.n⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h capacity * cursor count h ret

private def remainingVisitCost (cost : ℕ → ℕ) (count c : ℕ) : ℕ :=
  (((List.range count).drop c).map cost).sum

private theorem remainingVisitCost_succ (cost : ℕ → ℕ) {count c : ℕ} (hc : c < count) :
    remainingVisitCost cost count c = cost c + remainingVisitCost cost count (c + 1) := by
  unfold remainingVisitCost
  have hi : c < (List.range count).length := by simpa
  rw [List.drop_eq_getElem_cons hi, List.getElem_range, List.map_cons, List.sum_cons]

/-- The traversal takes the sum of the visit costs plus linear loop overhead. -/
theorem traverseGrowChildren_meets {w capacity : ℕ} {p : Program} {f visitP : ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn} {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (traverseGrowChildren visitP))
    (hv : ∀ c, Meets w p visitP ((growVisitAtSpec w capacity c ready cursor).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ => growVisitCost cost J L N count c labels)) :
    Meets w p f ((traverseGrowChildrenSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 40) := by
  sep_enter ⟨J, P, L, N, count, lid, labels⟩ with hJ hcomp hlid hw hlabels ha hspace hcap hready
  let V := pieceVerts L J.n count
  let E := adjOf (edgePairs J L count)
  let C c := growVisitCost cost J L N count c labels
  sep_for (fun c (st : List ℕ × ℕ) =>
    ⟨[no, ns, vo, vs, eo, es, ids, e, count, a, h, st.2, c],
      c ≤ count ∧ st.1.length = J.n ∧ st.2 < 2 ^ w,
      remainingVisitCost C count c + 20 * (count - c) + 5,
      [Assn.adj no ns count N, Assn.adj vo vs (count + 1) V, Assn.list ids st.1,
        Assn.list e (edgeCells J.edges), Assn.adj eo es (count + 1) E,
        Assn.list a labels, Assn.free h capacity, cursor c h st.2]⟩) with ⟨curIds, cur⟩
  · have hrem := remainingVisitCost_succ C hhi
    have hcap' := hcap c hhi
    have hvisit := hv c
    have hready' := hready c hhi
    unfold growVisitAtSpec growVisitReady at hvisit
    rw [hrem]
    sep_step from (J, P, L, N, count, c, curIds, labels)
    · dsimp only [C]
      push_cast
      wr_omega
    · simpa only [length_setIdsStep] using hinv_1
  · have hzero : remainingVisitCost C count count = 0 := by
      unfold remainingVisitCost
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl
    rw [hzero]
    sep_run
  · simp [remainingVisitCost, C]
    wr_omega

end MinorDecomp
