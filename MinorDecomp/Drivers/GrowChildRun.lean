module

public import MinorDecomp.Drivers.GrowChildPrepare
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Running Grow on one component bucket

Prepare the child in the caller's workspace and then pass its inputs to
Grow. The caller receives the child's result and still owns its input block.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

wram_def runBucketGrowChild (prepareP callP : ℕ)
    (no, ns, vo, vs, eo, es, ids, e, c, table, h, context) {
  privateCount := prepareP(no, ns, vo, vs, eo, es, ids, e, c, table, h)
  result := callP(h, privateCount, context)
  return result
}

def runBucketGrowChildSpec (w : ℕ)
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
      h + growChildInputWords b u m < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h (growChildInputWords b u m) * before (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0), b, u) h context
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
    Assn.list a labels * preparedGrowChildMemory (bucketPieceGraph J L N count c)
      ((N c ++ V c).map fun v => labels.getD v 0) h b u * after (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0), b, u) h context ret

/-- The child traversal adds work linear in the child's represented size. -/
theorem runBucketGrowChild_meets {w : ℕ} {p : Program} {f prepareP callP : ℕ}
    {before : GrowChildInput → ℕ → ℕ → Assn} {after : GrowChildInput → ℕ → ℕ → ℕ → Assn}
    {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (runBucketGrowChild prepareP callP))
    (hprep : Meets w p prepareP ((prepareBucketGrowChildSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 1000))
    (hcall : Meets w p callP ((callPreparedGrowChildSpec w before after).withCost
      fun x _ => cost x + 150)) :
    Meets w p f ((runBucketGrowChildSpec w before after).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ =>
        let V := pieceVerts L J.n count c
        let b := (N c).length
        let u := V.length
        136 * (b + u) + 80 * (pieceEdgeIds J L count c).length + 1200 +
          cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u)) := by
  sep_enter ⟨J, P, L, N, count, c, lid, labels⟩ with hJ hcomp hc hlid hw hlabels ha hspace
  let V := pieceVerts L J.n count c
  let b := (N c).length
  let u := V.length
  let C := bucketPieceGraph J L N count c
  let childLabels := (N c ++ V).map fun v => labels.getD v 0
  have hnv : C.n = b + u := List.length_append ..
  have hm : C.m = (pieceEdgeIds J L count c).length := List.length_map ..
  have hspace' : h + growChildInputWords b u C.m < 2 ^ w := hm.symm ▸ hspace
  have hu : u < 2 ^ w := by
    change h + (2 + (C.m + C.m) + (b + u) + b + (b + u)) < 2 ^ w at hspace'
    wr_omega
  sep_step from (J, P, L, N, count, c, lid, labels)
  rw [hprivateCount]
  have hmem : preparedGrowChildMemory C childLabels h b u =
      Assn.list h C.encode *
      Assn.list (h + (2 + ((pieceEdgeIds J L count c).length + (pieceEdgeIds J L count c).length)))
        childLabels *
      Assn.list (h + (2 + ((pieceEdgeIds J L count c).length + (pieceEdgeIds J L count c).length)) +
        (b + u)) (List.range b) *
      Assn.list (h + (2 + ((pieceEdgeIds J L count c).length + (pieceEdgeIds J L count c).length)) +
        (b + u) + b) (growChildBits b u) := by rw [preparedGrowChildMemory, hm]
  sep_apply hmem.symm
  sep_step from (C, childLabels, b, u)
  sep_run
  dsimp only [C, childLabels, b, u, V]
  wr_omega

/-- Return the child input block to the caller after Grow returns. -/
wram_def visitBucketGrowChild (runP fillP : ℕ)
    (no, ns, vo, vs, eo, es, ids, e, c, table, h, context, size) {
  result := runP(no, ns, vo, vs, eo, es, ids, e, c, table, h, context)
  tmp := fillP(h, size, 0)
  return result
}

def visitBucketGrowChildSpec (w : ℕ)
    (before : GrowChildInput → ℕ → ℕ → Assn) (after : GrowChildInput → ℕ → ℕ → ℕ → Assn) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid, labels) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h, context, growChildInputWords b u m] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      h + growChildInputWords b u m < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h (growChildInputWords b u m) * before (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0), b, u) h context
  post := fun (J, _, L, N, count, c, lid, labels) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h, context, growChildInputWords b u m] ∧ ret < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 b) (V c) b u) *
    Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h (growChildInputWords b u m) * after (bucketPieceGraph J L N count c, (N c ++ V c).map (fun v => labels.getD v 0), b, u) h context ret

/-- A sibling may reuse the cleared child input block. -/
theorem visitBucketGrowChild_meets {w : ℕ} {p : Program} {f runP fillP : ℕ}
    {before : GrowChildInput → ℕ → ℕ → Assn} {after : GrowChildInput → ℕ → ℕ → ℕ → Assn}
    {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (visitBucketGrowChild runP fillP))
    (hf : p.procs[fillP]? = some WordRAM.Std.fill)
    (hr : Meets w p runP ((runBucketGrowChildSpec w before after).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ =>
        let V := pieceVerts L J.n count c
        let b := (N c).length
        let u := V.length
        136 * (b + u) + 80 * (pieceEdgeIds J L count c).length + 1200 +
          cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u))) :
    Meets w p f ((visitBucketGrowChildSpec w before after).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ =>
        let V := pieceVerts L J.n count c
        let b := (N c).length
        let u := V.length
        let m := (pieceEdgeIds J L count c).length
        136 * (b + u) + 80 * m + 1280 + 14 * growChildInputWords b u m +
          cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u)) := by
  have hfill := WordRAM.Std.fill_meets (w := w) hf
  sep_enter ⟨J, P, L, N, count, c, lid, labels⟩ with hJ hcomp hc hlid hw hlabels ha hspace
  let V := pieceVerts L J.n count c
  let b := (N c).length
  let u := V.length
  let C := bucketPieceGraph J L N count c
  let childLabels := (N c ++ V).map fun v => labels.getD v 0
  let xs := C.encode ++ childLabels ++ List.range b ++ growChildBits b u
  have hm : C.m = (pieceEdgeIds J L count c).length := List.length_map ..
  have hlen : childLabels.length = b + u := by simp [childLabels, b, u]
  have hx : xs.length = growChildInputWords b u (pieceEdgeIds J L count c).length :=
    (growChildInput_length C childLabels b u hlen).trans (congrArg _ hm)
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hxFit : h + xs.length < 2 ^ w := hx.symm ▸ hspace
  sep_step from (J, P, L, N, count, c, lid, labels)
  have hpack : Assn.list h xs = preparedGrowChildMemory C childLabels h b u :=
    growChildInput_list h C childLabels b u hlen
  sep_apply hpack.symm
  rw [← hx]
  sep_step from (xs, 0)
  rw [hx]
  sep_apply (show Assn.list h (List.replicate (growChildInputWords b u
    (pieceEdgeIds J L count c).length) 0) = Assn.free h
      (growChildInputWords b u (pieceEdgeIds J L count c).length) from rfl)
  sep_run

/-- At a node of Grow, preparation, dispatch and clearing over all child
buckets add linear work for fixed split bound (Lemma 5.2). -/
theorem visitBucketGrowChild_overhead_sum_le {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count R : ℕ} (hJ : J.IsValid)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hb : ∀ v (hv : v < J.n ∧ v ∉ P), (J.openNbr (J.compOff P v hv)).card ≤ 6 * R) :
    ((List.range count).map fun c =>
      let u := (pieceVerts L J.n count c).length
      let b := (N c).length
      let m := (pieceEdgeIds J L count c).length
      136 * (b + u) + 80 * m + 1280 + 14 * growChildInputWords b u m).sum ≤
      (178 * (6 * R + 1) + 1308) * J.size := by
  let S c := (bucketPieceGraph J L N count c).size
  let W c :=
    let u := (pieceVerts L J.n count c).length
    let b := (N c).length
    let m := (pieceEdgeIds J L count c).length
    136 * (b + u) + 80 * m + 1280 + 14 * growChildInputWords b u m
  have hlocal (c : ℕ) : W c ≤ 178 * S c + 1308 := by
    have hspace := growChildInputWords_le J L N count c
    simp only [S, Graph.size, Graph.m, bucketPieceGraph, List.length_append,
      List.length_map] at hspace ⊢
    dsimp only [W]
    wr_omega
  have hsum (cs : List ℕ) : (cs.map W).sum ≤ 178 * (cs.map S).sum + 1308 * cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := hlocal c
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      wr_omega
  have hsize : ((List.range count).map S).sum ≤ (6 * R + 1) * J.size :=
    grow_bucket_size hJ h hb
  have hcount : count ≤ J.size := h.2.1.trans (Nat.le_add_right _ _)
  calc
    _ ≤ 178 * ((List.range count).map S).sum + 1308 * count := by
      simpa only [List.length_range] using hsum (List.range count)
    _ ≤ 178 * ((6 * R + 1) * J.size) + 1308 * J.size :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsize) (Nat.mul_le_mul_left _ hcount)
    _ = _ := by rw [Nat.add_mul (178 * (6 * R + 1)), Nat.mul_assoc 178 (6 * R + 1)]

end MinorDecomp
