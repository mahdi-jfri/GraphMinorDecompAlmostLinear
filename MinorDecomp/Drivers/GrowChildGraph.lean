module

public import MinorDecomp.Drivers.GrowChild
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Writing the graph of one Grow child

Update the shared local ID table on the two vertex buckets, then emit the
edges from this child's edge bucket in the new numbering.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

wram_def writeGrowChildGraph (idsP graphP : ℕ)
    (ns, ni, n, vs, vi, v, ids, e, es, ei, m, out) {
  tmp := idsP(ns, ni, n, vs, vi, v, ids)
  tmp := graphP(e, es, ei, m, ids, n + v, out)
  return 0
}

def writeGrowChildGraphSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid) args =>
    ⨆ (ns : ℕ) (vs : ℕ) (ids : ℕ) (e : ℕ) (es : ℕ) (out : ℕ),
    let V := pieceVerts L J.n count
    let E := pieceEdgeIds J L count c
    ⌜args = [ns, start N c, (N c).length, vs, start V c, (V c).length, ids, e, es,
        start (adjOf (edgePairs J L count)) c, E.length, out] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      (N c).length + (V c).length < 2 ^ w ∧ out + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list ns (targets count N) * Assn.list vs (targets (count + 1) V) *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.list es (targets (count + 1) (adjOf (edgePairs J L count))) *
    Assn.list out (List.replicate (2 + (E.length + E.length)) 0)
  post := fun (J, _, L, N, count, c, lid) args ret =>
    ⨆ (ns : ℕ) (vs : ℕ) (ids : ℕ) (e : ℕ) (es : ℕ) (out : ℕ),
    let V := pieceVerts L J.n count
    let E := pieceEdgeIds J L count c
    ⌜args = [ns, start N c, (N c).length, vs, start V c, (V c).length, ids, e, es,
        start (adjOf (edgePairs J L count)) c, E.length, out] ∧ ret = 0⌝ *
    Assn.list ns (targets count N) * Assn.list vs (targets (count + 1) V) *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length (V c).length) *
    Assn.list e (edgeCells J.edges) *
    Assn.list es (targets (count + 1) (adjOf (edgePairs J L count))) *
    Assn.list out (bucketPieceGraph J L N count c).encode

def writeGrowChildGraphCost (J : Graph) (L : List ℕ) (N : ℕ → List ℕ) (count c : ℕ) : ℕ :=
  45 * ((N c).length + (pieceVerts L J.n count c).length) +
    80 * (pieceEdgeIds J L count c).length + 120

/-- Writing one child graph takes linear time in that child's order and size. -/
theorem writeGrowChildGraph_meets {w : ℕ} {p : Program} {f idsP graphP : ℕ}
    (hp : p.procs[f]? = some (writeGrowChildGraph idsP graphP))
    (hi : p.procs[idsP]? = some writeLocalIds)
    (hg : p.procs[graphP]? = some emitPieceGraph) :
    Meets w p f ((writeGrowChildGraphSpec w).withCost fun x _ =>
      writeGrowChildGraphCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1) := by
  have hids := writeLocalIds_meets (w := w) hi
  have hgraph := emitPieceGraph_meets (w := w) hg
  sep_enter ⟨J, P, L, N, count, c, lid⟩ with hJ hcomp hc hlid hsize hout hw
  let V := pieceVerts L J.n count
  let next := setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length (V c).length
  have hN := (hcomp.2.2.2.2.2.2.2 c hc).2
  have hb : ∀ u ∈ N c, u < lid.length := fun u hu => hlid.symm ▸ ((hN u).mp hu).1
  have hv : ∀ u ∈ V c, u < lid.length :=
    fun _ hu => hlid.symm ▸ ((mem_pieceVerts_iff L J.n count hc).mp hu).1
  have hw' : 1 < 2 ^ w := by wr_omega
  have hvalid := hJ.1
  have he := growChild_bucketEdgeEndpoints hJ hcomp hc
  obtain ⟨hn, hindex⟩ := growChild_bucketLocalIds hcomp hc hlid
  change next.length = J.n at hn
  change ∀ u ∈ N c ++ V c, next.getD u 0 = (N c ++ V c).idxOf u at hindex
  unfold writeGrowChildGraphCost
  sep_step from (count, N, V, c, lid)
  have hsum : (N c).length + (V c).length = (N c ++ V c).length := (List.length_append ..).symm
  rw [hsum]
  sep_step from (J, L, N, count, c, next)
  sep_run

/-- Read the offsets for the three buckets and write the child graph. -/
wram_def writeBucketChildGraph (graphP : ℕ) (no, ns, vo, vs, eo, es, ids, e, c, out) {
  ni := mem[no + c]
  n := mem[no + c + 1] - ni
  vi := mem[vo + c]
  v := mem[vo + c + 1] - vi
  ei := mem[eo + c]
  m := mem[eo + c + 1] - ei
  tmp := graphP(ns, ni, n, vs, vi, v, ids, e, es, ei, m, out)
  return 0
}

def writeBucketChildGraphSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (J, P, L, N, count, c, lid) args =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (ids : ℕ) (e : ℕ) (es : ℕ) (out : ℕ),
    let V := pieceVerts L J.n count
    let E := pieceEdgeIds J L count c
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, out] ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ c < count ∧ lid.length = J.n ∧
      (N c).length + (V c).length < 2 ^ w ∧ out + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list out (List.replicate (2 + (E.length + E.length)) 0)
  post := fun (J, _, L, N, count, c, lid) args ret =>
    ⨆ (no : ℕ) (ns : ℕ) (vo : ℕ) (vs : ℕ) (eo : ℕ) (ids : ℕ) (e : ℕ) (es : ℕ) (out : ℕ),
    let V := pieceVerts L J.n count
    ⌜args = [no, ns, vo, vs, eo, es, ids, e, c, out] ∧ ret = 0⌝ *
    Assn.adj no ns count N * Assn.adj vo vs (count + 1) V *
    Assn.list ids (setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length (V c).length) *
    Assn.list e (edgeCells J.edges) *
    Assn.adj eo es (count + 1) (adjOf (edgePairs J L count)) *
    Assn.list out (bucketPieceGraph J L N count c).encode

theorem grow_offsets_getElem_start (numC : ℕ) (F : ℕ → List ℕ) {c : ℕ} (hc : c < numC) :
    (offsets numC F)[c]'(by rw [length_offsets]; wr_omega) = start F c ∧
    (offsets numC F)[c + 1]'(by rw [length_offsets]; wr_omega) = start F c + (F c).length := by
  have h1 : (offsets numC F)[c]'(by rw [length_offsets]; wr_omega) = start F c := by
    simp [offsets, List.getElem_map, List.getElem_range]
  have h2 : (offsets numC F)[c + 1]'(by rw [length_offsets]; wr_omega) = start F (c + 1) := by
    simp [offsets, List.getElem_map, List.getElem_range]
  rw [start_succ] at h2
  exact ⟨h1, h2⟩

/-- Reading bucket offsets adds constant time to the child graph writer. -/
theorem writeBucketChildGraph_meets {w : ℕ} {p : Program} {f graphP : ℕ}
    (hp : p.procs[f]? = some (writeBucketChildGraph graphP))
    (hg : Meets w p graphP ((writeGrowChildGraphSpec w).withCost fun x _ =>
      writeGrowChildGraphCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1)) :
    Meets w p f ((writeBucketChildGraphSpec w).withCost fun x _ =>
      writeGrowChildGraphCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 + 150) := by
  sep_enter ⟨J, P, L, N, count, c, lid⟩ with hJ hcomp hc hlid hsize hout hw
  let V := pieceVerts L J.n count
  let E := adjOf (edgePairs J L count)
  have hc' : c < count + 1 := by wr_omega
  have hnlen := length_offsets count N
  have hvlen := length_offsets (count + 1) V
  have helen := length_offsets (count + 1) E
  have hN := grow_offsets_getElem_start count N hc
  have hV := grow_offsets_getElem_start (count + 1) V hc'
  have hE := grow_offsets_getElem_start (count + 1) E hc'
  sep_apply (adj_eq no ns count N).symm
  sep_apply (adj_eq vo vs (count + 1) V).symm
  sep_apply (adj_eq eo es (count + 1) E).symm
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
  sep_step
  rw [hE.1] at hei
  rw [hei]
  sep_step
  rw [hE.2, Nat.add_sub_cancel_left] at hm
  rw [hm]
  sep_step from (J, P, L, N, count, c, lid)
  sep_apply adj_eq no ns count N
  sep_apply adj_eq vo vs (count + 1) V
  sep_apply adj_eq eo es (count + 1) E
  sep_run

end MinorDecomp
