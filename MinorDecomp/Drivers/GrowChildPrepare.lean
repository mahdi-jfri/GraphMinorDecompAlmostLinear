module

public import MinorDecomp.Drivers.GrowChildLabels
import MinorDecomp.Drivers.Contracts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

wram_def prepareGrowChild (graphP labelsP initP : ℕ)
    (no, ns, vo, vs, eo, es, ids, e, c, out, table, dst, boundary, marks) {
  tmp := graphP(no, ns, vo, vs, eo, es, ids, e, c, out)
  tmp := labelsP(table, no, ns, vo, vs, c, dst)
  privateCount := initP(no, vo, c, boundary, marks)
  return privateCount
}

def prepareGrowChildSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid, labels) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (ids : ℕ) (e : ℕ) (es : ℕ) (out : ℕ) (a : ℕ) (d : ℕ) (b : ℕ) (m : ℕ),
    let V := pieceVerts L J.n count
    let E := pieceEdgeIds J L count c
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, out, a, d, b, m] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      (N c).length + (V c).length < 2 ^ w ∧ out + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧
      J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      d + (N c).length + (V c).length < 2 ^ w ∧ b + (N c).length < 2 ^ w ∧
      m + (N c).length + (V c).length < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list out (List.replicate (2 + (E.length + E.length)) 0) *
    Assn.list a labels * Assn.list d (List.replicate ((N c).length + (V c).length) 0) *
    Assn.free b (N c).length * Assn.free m ((N c).length + (V c).length)
  post := fun (J, _, L, N, count, c, lid, labels) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (ids : ℕ) (e : ℕ) (es : ℕ) (out : ℕ) (a : ℕ) (d : ℕ) (b : ℕ) (m : ℕ),
    let V := pieceVerts L J.n count
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, out, a, d, b, m] ∧ ret = (V c).length⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length (V c).length) *
    Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list out (bucketPieceGraph J L N count c).encode *
    Assn.list a labels * Assn.list d ((N c ++ V c).map fun u => labels.getD u 0) *
    Assn.list b (List.range (N c).length) *
    Assn.list m (growChildBits (N c).length (V c).length)

/-- Preparing a child uses time linear in its vertex and edge counts. -/
theorem prepareGrowChild_meets {w : ℕ} {p : Program} {f graphP labelsP initP : ℕ}
    (hp : p.procs[f]? = some (prepareGrowChild graphP labelsP initP))
    (hg : Meets w p graphP ((writeBucketChildGraphSpec w).withCost fun x _ =>
      writeGrowChildGraphCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 + 150))
    (hl : Meets w p labelsP ((writeBucketChildLabelsSpec w).withCost
      fun ⟨_, N, V, _, _, c⟩ _ => 66 * ((N c).length + (V c).length) + 220))
    (hi : Meets w p initP ((initBucketGrowChildSpec w).withCost
      fun ⟨N, V, _, c⟩ _ => 25 * (N c).length + 14 * (V c).length + 170)) :
    Meets w p f ((prepareGrowChildSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 750) := by
  sep_enter ⟨J, P, L, N, count, c, lid, labels⟩ with hJ hcomp hc hlid hsize hout hw
    hlabels ha hd hb hm
  let V := pieceVerts L J.n count
  let old := List.replicate ((N c).length + (V c).length) 0
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hold : old.length = (N c).length + (V c).length := List.length_replicate
  change (N c).length + (V c).length < 2 ^ w at hsize
  have hvfit : (V c).length < 2 ^ w := by wr_omega
  have hlookup : ∀ u ∈ N c ++ V c, u < labels.length := by
    intro u hu
    apply Nat.lt_of_lt_of_le _ hlabels
    rcases List.mem_append.mp hu with hN | hV
    · exact (((hcomp.2.2.2.2.2.2.2 c hc).2 u).mp hN).1
    · exact ((mem_pieceVerts_iff L J.n count hc).mp hV).1
  sep_step from (J, P, L, N, count, c, lid)
  sep_step from (labels, N, V, old, count, c)
  sep_apply (adj_eq no ns count N).symm
  sep_apply (adj_eq vo vs (count + 1) V).symm
  sep_step from (N, V, count, c)
  sep_apply adj_eq no ns count N
  sep_apply adj_eq vo vs (count + 1) V
  unfold writeGrowChildGraphCost
  sep_run
  dsimp only [V]
  wr_omega

/-- Reserve a contiguous block for the inputs of one recursive Grow call. -/
def growChildInputWords (boundary privateCount edgeCount : ℕ) : ℕ :=
  let n := boundary + privateCount
  (2 + (edgeCount + edgeCount)) + n + boundary + n

/-- A child's workspace is bounded by its represented input size. -/
theorem growChildInputWords_le (J : Graph) (L : List ℕ) (N : ℕ → List ℕ) (count c : ℕ) :
    growChildInputWords (N c).length (pieceVerts L J.n count c).length
      (pieceEdgeIds J L count c).length ≤ 3 * (bucketPieceGraph J L N count c).size + 2 := by
  simp only [growChildInputWords, Graph.size, Graph.m, bucketPieceGraph,
    List.length_append, List.length_map]
  wr_omega

/-- Put the child graph, label table, boundary and marks in one workspace block. -/
wram_def prepareGrowChildAt (prepareP : ℕ)
    (no, ns, vo, vs, eo, es, ids, e, c, table, h, n, b, m) {
  labels := h + 2 + m + m
  boundary := labels + n
  marks := boundary + b
  privateCount := prepareP(no, ns, vo, vs, eo, es, ids, e, c, h, table, labels, boundary, marks)
  return privateCount
}

def prepareGrowChildAtSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid, labels) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h, b + u, b, m] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      h + growChildInputWords b u m < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h (growChildInputWords b u m)
  post := fun (J, _, L, N, count, c, lid, labels) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    let d := h + (2 + (m + m))
    let x := d + (b + u)
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h, b + u, b, m] ∧ ret = u⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 b) (V c) b u) *
    Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.list h (bucketPieceGraph J L N count c).encode *
    Assn.list d ((N c ++ V c).map fun v => labels.getD v 0) *
    Assn.list x (List.range b) * Assn.list (x + b) (growChildBits b u)

/-- The contiguous workspace layout adds only constant work to preparing a child. -/
theorem prepareGrowChildAt_meets {w : ℕ} {p : Program} {f prepareP : ℕ}
    (hp : p.procs[f]? = some (prepareGrowChildAt prepareP))
    (hc : Meets w p prepareP ((prepareGrowChildSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 750)) :
    Meets w p f ((prepareGrowChildAtSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 850) := by
  sep_enter ⟨J, P, L, N, count, c, lid, labels⟩ with hJ hcomp hvalid hlid hw hlabels ha hspace
  let b := (N c).length
  let u := (pieceVerts L J.n count c).length
  let m := (pieceEdgeIds J L count c).length
  let k := 2 + (m + m)
  let n := b + u
  let d := h + k
  let x := d + n
  let z := x + b
  change h + (k + n + b + n) < 2 ^ w at hspace
  have hgraph : h + 2 < 2 ^ w := by dsimp [k] at hspace; wr_omega
  have hn : n < 2 ^ w := by wr_omega
  have hd : d + b + u < 2 ^ w := by dsimp [d, n] at *; wr_omega
  have hx : x + b < 2 ^ w := by dsimp [x, d, n] at *; wr_omega
  have hz : z + b + u < 2 ^ w := by dsimp [z, x, d, n] at *; wr_omega
  have hu : u < 2 ^ w := by dsimp [n] at hn; wr_omega
  have hsplit : Assn.free h (growChildInputWords b u m) =
      Assn.list h (List.replicate k 0) * Assn.list d (List.replicate n 0) *
        Assn.free x b * Assn.free z n := by
    change Assn.free h (k + n + b + n) = _
    rw [Assn.free_add' h (k + n + b) n, Assn.free_add' h (k + n) b, Assn.free_add' h k n]
    have hx' : h + (k + n) = x := by dsimp [x, d]; wr_omega
    have hz' : h + (k + n + b) = z := by dsimp [z, x, d]; wr_omega
    rw [hx', hz']
    rfl
  sep_apply hsplit
  sep_step
  have hlabelPtr : labels_1 = d := by dsimp [d, k, m]; wr_omega
  rw [hlabelPtr]
  sep_step
  have hboundaryPtr : boundary = x := by dsimp [x, n, b, u]; wr_omega
  rw [hboundaryPtr]
  sep_step
  have hmarkPtr : marks = z := by dsimp [z, b]; wr_omega
  rw [hmarkPtr]
  sep_step from (J, P, L, N, count, c, lid, labels)
  sep_run

/-- Read all child sizes and prepare its inputs at the workspace cursor. -/
wram_def prepareBucketGrowChild (prepareP : ℕ) (no, ns, vo, vs, eo, es, ids, e, c, table, h) {
  lo := mem[no + c]
  b := mem[no + c + 1] - lo
  vlo := mem[vo + c]
  u := mem[vo + c + 1] - vlo
  elo := mem[eo + c]
  m := mem[eo + c + 1] - elo
  privateCount := prepareP(no, ns, vo, vs, eo, es, ids, e, c, table, h, b + u, b, m)
  return privateCount
}

def prepareBucketGrowChildSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid, labels) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      h + growChildInputWords b u m < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.free h (growChildInputWords b u m)
  post := fun (J, _, L, N, count, c, lid, labels) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (es : ℕ) (ids : ℕ)
      (e : ℕ) (a : ℕ) (h : ℕ),
    let V := pieceVerts L J.n count
    let b := (N c).length
    let u := (V c).length
    let m := (pieceEdgeIds J L count c).length
    let d := h + (2 + (m + m))
    let x := d + (b + u)
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, a, h] ∧ ret = u⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 b) (V c) b u) *
    Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list a labels * Assn.list h (bucketPieceGraph J L N count c).encode *
    Assn.list d ((N c ++ V c).map fun v => labels.getD v 0) *
    Assn.list x (List.range b) * Assn.list (x + b) (growChildBits b u)

/-- The bucket-based workspace entry takes linear time in the child size. -/
theorem prepareBucketGrowChild_meets {w : ℕ} {p : Program} {f prepareP : ℕ}
    (hp : p.procs[f]? = some (prepareBucketGrowChild prepareP))
    (hc : Meets w p prepareP ((prepareGrowChildAtSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 850)) :
    Meets w p f ((prepareBucketGrowChildSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 1000) := by
  sep_enter ⟨J, P, L, N, count, c, lid, labels⟩ with hJ hcomp hvalid hlid hw hlabels ha hspace
  let V := pieceVerts L J.n count
  let E := adjOf (edgePairs J L count)
  have hc' : c < count + 1 := by wr_omega
  have hnlen := length_offsets count N
  have hvlen := length_offsets (count + 1) V
  have helen := length_offsets (count + 1) E
  have hN := grow_offsets_getElem_start count N hvalid
  have hV := grow_offsets_getElem_start (count + 1) V hc'
  have hE := grow_offsets_getElem_start (count + 1) E hc'
  have hsizeFit : (N c).length + (V c).length < 2 ^ w := by
    change h + growChildInputWords (N c).length (V c).length (E c).length < 2 ^ w at hspace
    change h + (2 + ((E c).length + (E c).length) + ((N c).length + (V c).length) +
      (N c).length + ((N c).length + (V c).length)) < 2 ^ w at hspace
    wr_omega
  have huFit : (V c).length < 2 ^ w := by wr_omega
  sep_apply (adj_eq no ns count N).symm
  sep_apply (adj_eq vo vs (count + 1) V).symm
  sep_apply (adj_eq eo es (count + 1) E).symm
  sep_step
  rw [hN.1] at hlo
  rw [hlo]
  sep_step
  rw [hN.2, Nat.add_sub_cancel_left] at hb
  rw [hb]
  sep_step
  rw [hV.1] at hvlo
  rw [hvlo]
  sep_step
  rw [hV.2, Nat.add_sub_cancel_left] at hu
  rw [hu]
  sep_step
  rw [hE.1] at helo
  rw [helo]
  sep_step
  rw [hE.2, Nat.add_sub_cancel_left] at hm
  rw [hm]
  sep_apply adj_eq no ns count N
  sep_apply adj_eq vo vs (count + 1) V
  sep_apply adj_eq eo es (count + 1) E
  sep_step from (J, P, L, N, count, c, lid, labels)
  sep_run

/-- The prepared inputs may be treated as one list when clearing the workspace. -/
theorem growChildInput_list (h : ℕ) (J : Graph) (labels : List ℕ) (b u : ℕ)
    (hsize : labels.length = b + u) :
    let d := h + (2 + (J.m + J.m))
    let x := d + (b + u)
    Assn.list h (J.encode ++ labels ++ List.range b ++ growChildBits b u) =
      Assn.list h J.encode * Assn.list d labels *
        Assn.list x (List.range b) * Assn.list (x + b) (growChildBits b u) := by
  have hj : J.encode.length = 2 + (J.m + J.m) := by rw [graph_encode_length]; wr_omega
  simp only [Assn.list_append, List.length_append, List.length_range, hj, hsize]
  rw [← Nat.add_assoc h (2 + (J.m + J.m)) (b + u),
    ← Nat.add_assoc h (2 + (J.m + J.m) + (b + u)) b,
    ← Nat.add_assoc h (2 + (J.m + J.m)) (b + u)]

/-- The four input records occupy exactly the allocated words. -/
theorem growChildInput_length (J : Graph) (labels : List ℕ) (b u : ℕ)
    (hsize : labels.length = b + u) :
    (J.encode ++ labels ++ List.range b ++ growChildBits b u).length =
      growChildInputWords b u J.m := by
  simp only [List.length_append, List.length_range, graph_encode_length, hsize,
    growChildBits, List.length_replicate, growChildInputWords]
  wr_omega

/-- Clear the occupied child input block before reusing it for a sibling. -/
wram_def clearGrowChildInputs (fillP : ℕ) (h, b, u, m) {
  n := b + u
  size := 2 + m + m + n + b + n
  tmp := fillP(h, size, 0)
  return 0
}

wram_def callPreparedGrowChild (growP : ℕ) (h, privateCount, context) {
  n := mem[h]
  m := mem[h + 1]
  boundaryCount := n - privateCount
  len := 2 + m + m
  labels := h + len
  boundary := labels + n
  marks := boundary + boundaryCount
  tail := marks + n
  result := growP(h, len, labels, boundary, boundaryCount, marks, privateCount, context, tail)
  return result
}

def preparedGrowChildArgs (J : Graph) (h b u context : ℕ) : List ℕ :=
  let len := 2 + (J.m + J.m)
  let d := h + len
  let x := d + (b + u)
  let z := x + b
  [h, len, d, x, b, z, u, context, z + (b + u)]

def preparedGrowChildMemory (J : Graph) (labels : List ℕ) (h b u : ℕ) : Assn :=
  let d := h + (2 + (J.m + J.m))
  let x := d + (b + u)
  Assn.list h J.encode * Assn.list d labels *
    Assn.list x (List.range b) * Assn.list (x + b) (growChildBits b u)

abbrev GrowChildInput := Graph × List ℕ × ℕ × ℕ

def preparedGrowChildCallSpec (w : ℕ)
    (before : GrowChildInput → ℕ → ℕ → Assn) (after : GrowChildInput → ℕ → ℕ → ℕ → Assn) :
    Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (J, labels, b, u) args => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = preparedGrowChildArgs J h b u context ∧ J.n = b + u ∧ 2 < 2 ^ w ∧
      h + growChildInputWords b u J.m < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * before (J, labels, b, u) h context
  post := fun (J, labels, b, u) args ret => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = preparedGrowChildArgs J h b u context ∧ ret < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * after (J, labels, b, u) h context ret

def callPreparedGrowChildSpec (w : ℕ)
    (before : GrowChildInput → ℕ → ℕ → Assn) (after : GrowChildInput → ℕ → ℕ → ℕ → Assn) :
    Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (J, labels, b, u) args => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = [h, u, context] ∧ J.n = b + u ∧ 2 < 2 ^ w ∧
      h + growChildInputWords b u J.m < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * before (J, labels, b, u) h context
  post := fun (J, labels, b, u) args ret => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = [h, u, context] ∧ ret < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * after (J, labels, b, u) h context ret


/-- Decoding a child's input layout adds constant cost to its Grow call. -/
theorem callPreparedGrowChild_meets {w : ℕ} {p : Program} {f growP : ℕ}
    {before : GrowChildInput → ℕ → ℕ → Assn} {after : GrowChildInput → ℕ → ℕ → ℕ → Assn}
    {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (callPreparedGrowChild growP))
    (hg : Meets w p growP ((preparedGrowChildCallSpec w before after).withCost fun x _ => cost x)) :
    Meets w p f ((callPreparedGrowChildSpec w before after).withCost fun x _ => cost x + 150) := by
  sep_enter ⟨J, labels, b, u⟩ with hn hw hfit
  let k := 2 + (J.m + J.m)
  let d := h + k
  let x := d + (b + u)
  let z := x + b
  -- keep the original input-size bound for the child call
  have hfit0 : h + growChildInputWords b u J.m < 2 ^ w := hfit
  change h + (k + (b + u) + b + (b + u)) < 2 ^ w at hfit
  have h₀ : 0 < J.encode.length := by rw [graph_encode_length]; wr_omega
  have h₁ : 1 < J.encode.length := by rw [graph_encode_length]; wr_omega
  have hfirst : J.encode[0]'h₀ = J.n := rfl
  have hsecond : J.encode[1]'h₁ = J.m := rfl
  unfold preparedGrowChildMemory
  sep_step
  rw [hfirst, hn] at hn_1
  rw [hn_1]
  sep_step
  rw [hsecond] at hm
  rw [hm]
  sep_step
  rw [Nat.add_sub_cancel] at hboundaryCount
  rw [hboundaryCount]
  sep_step
  have hk : len = k := by dsimp [k]; wr_omega
  rw [hk]
  sep_step
  sep_step
  sep_step
  sep_step
  have hpack : preparedGrowChildMemory J labels h b u =
      Assn.list h J.encode * Assn.list (h + (2 + (J.m + J.m))) labels *
      Assn.list (h + (2 + (J.m + J.m)) + (b + u)) (List.range b) *
      Assn.list (h + (2 + (J.m + J.m)) + (b + u) + b) (growChildBits b u) := by
    unfold preparedGrowChildMemory
    rfl
  sep_apply hpack.symm
  sep_step from (J, labels, b, u)
  have hh : h = h_1 := congrArg (fun xs : List ℕ => xs.getD 0 0) h_2
  have hc : context = context_1 := congrArg (fun xs : List ℕ => xs.getD 7 0) h_2
  subst h_1
  subst context_1
  sep_run

/-- Read the size of a child's input block from its bucket offsets (Lemma 5.2). -/
wram_def growChildSize (no, vo, eo, c) {
  lo := mem[no + c]
  b := mem[no + c + 1] - lo
  vlo := mem[vo + c]
  u := mem[vo + c + 1] - vlo
  elo := mem[eo + c]
  m := mem[eo + c + 1] - elo
  n := b + u
  return 2 + (m + m) + n + b + n
}

def growChildSizeSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (N, V, E, count, c) args => ⨆ (no : ℕ) (vo : ℕ) (eo : ℕ),
    ⌜args = [no, vo, eo, c] ∧ c < count ∧
      growChildInputWords (N c).length (V c).length (E c).length < 2 ^ w⌝ *
    Assn.list no (offsets count N) * Assn.list vo (offsets (count + 1) V) *
    Assn.list eo (offsets (count + 1) E)
  post := fun (N, V, E, count, c) args ret => ⨆ (no : ℕ) (vo : ℕ) (eo : ℕ),
    ⌜args = [no, vo, eo, c] ∧
      ret = growChildInputWords (N c).length (V c).length (E c).length⌝ *
    Assn.list no (offsets count N) * Assn.list vo (offsets (count + 1) V) *
    Assn.list eo (offsets (count + 1) E)

/-- The workspace size is computed in constant time without scanning any bucket. -/
theorem growChildSize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some growChildSize) :
    Meets w p f ((growChildSizeSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨N, V, E, count, c⟩ with hc hfit
  have hc' : c < count + 1 := by wr_omega
  have hnlen := length_offsets count N
  have hvlen := length_offsets (count + 1) V
  have helen := length_offsets (count + 1) E
  have hN := grow_offsets_getElem_start count N hc
  have hV := grow_offsets_getElem_start (count + 1) V hc'
  have hE := grow_offsets_getElem_start (count + 1) E hc'
  unfold growChildInputWords at hfit
  dsimp only at hfit
  sep_step
  rw [hN.1] at hlo
  rw [hlo]
  sep_step
  rw [hN.2, Nat.add_sub_cancel_left] at hb
  rw [hb]
  sep_step
  rw [hV.1] at hvlo
  rw [hvlo]
  sep_step
  rw [hV.2, Nat.add_sub_cancel_left] at hu
  rw [hu]
  sep_step
  rw [hE.1] at helo
  rw [helo]
  sep_step
  rw [hE.2, Nat.add_sub_cancel_left] at hm
  rw [hm]
  sep_step
  rw [hn]
  sep_run

end MinorDecomp
