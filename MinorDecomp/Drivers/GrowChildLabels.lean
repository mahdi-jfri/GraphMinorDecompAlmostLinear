module

public import MinorDecomp.Drivers.GrowChildGraph
public import MinorDecomp.Drivers.GrowVertexWords
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Building the vertex lookup table for a child

The boundary bucket comes first, followed by the private vertex bucket.
Copy the two slices and translate each entry through the parent's labels.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

wram_def writeGrowChildLabels (copyP verticesP : ℕ)
    (table, ns, ni, n, vs, vi, v, dst) {
  tmp := copyP(ns, ni, dst, 0, n)
  tmp := copyP(vs, vi, dst, n, v)
  tmp := verticesP(table, dst, n + v)
  return 0
}

def growChildLabelIndices (ns vs : List ℕ) (ni n vi v : ℕ) : List ℕ :=
  (ns.drop ni).take n ++ (vs.drop vi).take v

private theorem take_drop_targets {count c : ℕ} (F : ℕ → List ℕ) (hc : c < count) :
    ((targets count F).drop (start F c)).take (F c).length = F c := by
  have hle : start F c + (F c).length ≤ (targets count F).length := by
    rw [length_targets, ← start_succ]
    exact start_mono F (by wr_omega)
  apply List.ext_getElem
  · simp
    wr_omega
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_drop]
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), targets_getD hc hj',
      List.getD_eq_getElem _ _ hj']

/-- The lookup indices are in the same order as the child graph's numbering. -/
theorem growChildLabelIndices_of_buckets {count c : ℕ} (N V : ℕ → List ℕ) (hc : c < count) :
    growChildLabelIndices (targets count N) (targets (count + 1) V)
      (start N c) (N c).length (start V c) (V c).length = N c ++ V c := by
  unfold growChildLabelIndices
  rw [take_drop_targets N hc, take_drop_targets V (by wr_omega)]

def writeGrowChildLabelsSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (labels, ns, vs, old, ni, n, vi, v) args =>
    ⨆ (a : ℕ) (s : ℕ) (t : ℕ) (d : ℕ),
    ⌜args = [a, s, ni, n, t, vi, v, d] ∧ 1 < 2 ^ w ∧
      a + labels.length < 2 ^ w ∧ d + n + v < 2 ^ w ∧
      ni + n ≤ ns.length ∧ vi + v ≤ vs.length ∧ old.length = n + v ∧
      (∀ u ∈ growChildLabelIndices ns vs ni n vi v, u < labels.length)⌝ *
    Assn.list a labels * Assn.list s ns * Assn.list t vs * Assn.list d old
  post := fun (labels, ns, vs, _, ni, n, vi, v) args ret =>
    ⨆ (a : ℕ) (s : ℕ) (t : ℕ) (d : ℕ),
    ⌜args = [a, s, ni, n, t, vi, v, d] ∧ ret = 0⌝ *
    Assn.list a labels * Assn.list s ns * Assn.list t vs *
    Assn.list d ((growChildLabelIndices ns vs ni n vi v).map fun u => labels.getD u 0)

/-- Building the child lookup table has cost linear in the child order. -/
theorem writeGrowChildLabels_meets {w : ℕ} {p : Program} {f copyP verticesP : ℕ}
    (hp : p.procs[f]? = some (writeGrowChildLabels copyP verticesP))
    (hc : p.procs[copyP]? = some WordRAM.Std.copySlice)
    (hv : p.procs[verticesP]? = some restoreGrowVertices) :
    Meets w p f ((writeGrowChildLabelsSpec w).withCost
      fun x _ => 66 * (x.2.2.2.2.2.1 + x.2.2.2.2.2.2.2) + 100) := by
  have hcopy := WordRAM.Std.copySlice_meets (w := w) hc
  have hvertices := restoreGrowVertices_meets (w := w) hv
  sep_enter ⟨labels, ns, vs, old, ni, n, vi, v⟩ with hw ha hd hn hv' hold hidx
  let N := (ns.drop ni).take n
  let V := (vs.drop vi).take v
  have hN : N.length = n := by simp [N]; wr_omega
  have hV : V.length = v := by simp [V]; wr_omega
  let mid := N ++ old.drop n
  have hmid : mid.length = n + v := by simp [mid, hN, hold]
  have hdst : d + (growChildLabelIndices ns vs ni n vi v).length < 2 ^ w := by
    change d + (N ++ V).length < 2 ^ w
    rw [List.length_append, hN, hV]
    wr_omega
  have hsize : n + v = (growChildLabelIndices ns vs ni n vi v).length := by
    change n + v = (N ++ V).length
    simp [hN, hV]
  sep_step from (ns, old, ni, 0, n)
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  sep_step from (vs, mid, vi, n, v)
  have hslice : mid.take n ++ (V ++ mid.drop (n + v)) =
      growChildLabelIndices ns vs ni n vi v := by
    rw [← hmid, List.drop_length, List.append_nil]
    change (N ++ old.drop n).take n ++ V = N ++ V
    rw [List.take_append_of_le_length hN.ge, List.take_of_length_le hN.le]
  rw [hslice, hsize]
  sep_step from (labels, growChildLabelIndices ns vs ni n vi v)
  sep_run

/-- Read the boundary and private ranges from the component buckets. -/
wram_def writeBucketChildLabels (labelsP : ℕ) (table, no, ns, vo, vs, c, dst) {
  ni := mem[no + c]
  n := mem[no + c + 1] - ni
  vi := mem[vo + c]
  v := mem[vo + c + 1] - vi
  tmp := labelsP(table, ns, ni, n, vs, vi, v, dst)
  return 0
}

def writeBucketChildLabelsSpec (w : ℕ) :
    Spec (List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (labels, N, V, old, count, c) args =>
    ⨆ (a : ℕ) (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (d : ℕ),
    ⌜args = [a, no, ns, vo, vs, c, d] ∧ 1 < 2 ^ w ∧ c < count ∧
      a + labels.length < 2 ^ w ∧ d + (N c).length + (V c).length < 2 ^ w ∧
      old.length = (N c).length + (V c).length ∧
      (∀ u ∈ N c ++ V c, u < labels.length)⌝ *
    Assn.list a labels * Assn.adj no ns count N * Assn.adj vo vs (count + 1) V * Assn.list d old
  post := fun (labels, N, V, _, count, c) args ret =>
    ⨆ (a : ℕ) (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (d : ℕ),
    ⌜args = [a, no, ns, vo, vs, c, d] ∧ ret = 0⌝ *
    Assn.list a labels * Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list d ((N c ++ V c).map fun u => labels.getD u 0)

/-- Reading both bucket ranges adds constant time to building the child lookup table. -/
theorem writeBucketChildLabels_meets {w : ℕ} {p : Program} {f labelsP : ℕ}
    (hp : p.procs[f]? = some (writeBucketChildLabels labelsP))
    (hl : Meets w p labelsP ((writeGrowChildLabelsSpec w).withCost
      fun x _ => 66 * (x.2.2.2.2.2.1 + x.2.2.2.2.2.2.2) + 100)) :
    Meets w p f ((writeBucketChildLabelsSpec w).withCost
      fun ⟨_, N, V, _, _, c⟩ _ => 66 * ((N c).length + (V c).length) + 220) := by
  sep_enter ⟨labels, N, V, old, count, c⟩ with hw hc ha hd hold hvtx
  have hc' : c < count + 1 := by wr_omega
  have hnlen := length_offsets count N
  have hvlen := length_offsets (count + 1) V
  have hN := grow_offsets_getElem_start count N hc
  have hV := grow_offsets_getElem_start (count + 1) V hc'
  have hNs : start N c + (N c).length ≤ (targets count N).length := by
    rw [length_targets, ← start_succ]
    exact start_mono _ (by wr_omega)
  have hVs : start V c + (V c).length ≤ (targets (count + 1) V).length := by
    rw [length_targets, ← start_succ]
    exact start_mono _ (by wr_omega)
  have hidx := growChildLabelIndices_of_buckets N V hc
  have hlookup : ∀ u ∈ growChildLabelIndices (targets count N) (targets (count + 1) V)
      (start N c) (N c).length (start V c) (V c).length, u < labels.length := hidx.symm ▸ hvtx
  sep_apply (adj_eq no ns count N).symm
  sep_apply (adj_eq vo vs (count + 1) V).symm
  sep_step
  rw [hN.1] at hni
  rw [hni]
  sep_step
  rw [hN.2, Nat.add_sub_cancel_left] at hn
  rw [hn]
  sep_step
  rw [hV.1] at hvi
  rw [hvi]
  sep_step
  rw [hV.2, Nat.add_sub_cancel_left] at hv
  rw [hv]
  sep_step from (labels, targets count N, targets (count + 1) V, old,
    start N c, (N c).length, start V c, (V c).length)
  rw [hidx]
  sep_apply adj_eq no ns count N
  sep_apply adj_eq vo vs (count + 1) V
  sep_run

/-- Initialize the boundary and private marks and return the private count. -/
wram_def initBucketGrowChild (initP : ℕ) (no, vo, c, boundary, marks) {
  ni := mem[no + c]
  n := mem[no + c + 1] - ni
  vi := mem[vo + c]
  v := mem[vo + c + 1] - vi
  tmp := initP(boundary, marks, n, v)
  return v
}

def initBucketGrowChildSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (N, V, count, c) args => ⨆ (no : ℕ) (vo : ℕ) (b : ℕ) (m : ℕ),
    ⌜args = [no, vo, c, b, m] ∧ c < count ∧ 1 < 2 ^ w ∧
      b + (N c).length < 2 ^ w ∧ m + (N c).length + (V c).length < 2 ^ w⌝ *
    Assn.list no (offsets count N) * Assn.list vo (offsets (count + 1) V) *
    Assn.free b (N c).length * Assn.free m ((N c).length + (V c).length)
  post := fun (N, V, count, c) args ret => ⨆ (no : ℕ) (vo : ℕ) (b : ℕ) (m : ℕ),
    ⌜args = [no, vo, c, b, m] ∧ ret = (V c).length⌝ *
    Assn.list no (offsets count N) * Assn.list vo (offsets (count + 1) V) *
    Assn.list b (List.range (N c).length) *
    Assn.list m (growChildBits (N c).length (V c).length)

/-- The bucket-based initialization is linear in the child order. -/
theorem initBucketGrowChild_meets {w : ℕ} {p : Program} {f initP : ℕ}
    (hp : p.procs[f]? = some (initBucketGrowChild initP))
    (hi : Meets w p initP ((initGrowChildSpec w).withCost fun x _ => 25 * x.1 + 14 * x.2 + 75)) :
    Meets w p f ((initBucketGrowChildSpec w).withCost
      fun ⟨N, V, _, c⟩ _ => 25 * (N c).length + 14 * (V c).length + 170) := by
  sep_enter ⟨N, V, count, c⟩ with hc hw hb hm
  have hc' : c < count + 1 := by wr_omega
  have hnlen := length_offsets count N
  have hvlen := length_offsets (count + 1) V
  have hN := grow_offsets_getElem_start count N hc
  have hV := grow_offsets_getElem_start (count + 1) V hc'
  have hvfit : (V c).length < 2 ^ w := by wr_omega
  sep_step
  rw [hN.1] at hni
  rw [hni]
  sep_step
  rw [hN.2, Nat.add_sub_cancel_left] at hn
  rw [hn]
  sep_step
  rw [hV.1] at hvi
  rw [hvi]
  sep_step
  rw [hV.2, Nat.add_sub_cancel_left] at hv
  rw [hv]
  sep_step from ((N c).length, (V c).length)
  sep_run

end MinorDecomp
