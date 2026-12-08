module

public import MinorDecomp.Drivers.GrowMark
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Private-vertex bits in the numbering of a child of Lemma 5.2. -/
def growChildBits (boundary privateCount : ℕ) : List ℕ :=
  List.replicate boundary 0 ++ List.replicate privateCount 1

/-- The first indices name the boundary, and the remaining indices have a private bit. -/
theorem growChildBits_private (b u v : ℕ) (hv : v < b + u) :
    (growChildBits b u).getD v 0 ≠ 0 ↔ b ≤ v := by
  unfold growChildBits
  have hlen : (List.replicate b (0 : ℕ) ++ List.replicate u 1).length = b + u := by simp
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hv)]
  by_cases h : v < b
  · simp [List.getElem_append_left (show v < (List.replicate b (0 : ℕ)).length by simpa),
      Nat.not_le_of_lt h]
  · have hh : (List.replicate b (0 : ℕ)).length ≤ v := by simp; wr_omega
    rw [List.getElem_append_right hh]
    simp [Nat.le_of_not_lt h]

/-- In the child numbering, the incoming boundary is exactly the open
neighbourhood of the connected private set. The two parts partition the
child's vertex range. -/
theorem growChild_partition {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (hJ : J.IsValid)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count) :
    let child := bucketPieceGraph J L N count c
    let B := Finset.range (N c).length
    let U := Finset.Ico (N c).length child.n
    child.IsConnectedSet U ∧ child.openNbr U = B ∧
      U ∪ B = Finset.range child.n ∧ Disjoint U B := by
  intro child B U
  obtain ⟨_, hn, _, hconn, heach⟩ := bucketPieceGraph_priv_conn_and_adj hJ h hc
  change (N c).length ≤ child.n at hn
  refine ⟨hconn, ?_, ?_, ?_⟩
  · ext v
    rw [Graph.mem_openNbr]
    change (v < child.n ∧ v ∉ Finset.Ico (N c).length child.n ∧ _) ↔ v ∈ Finset.range (N c).length
    rw [Finset.mem_range]
    constructor
    · rintro ⟨hv, hnot, _⟩
      by_contra hh
      exact hnot (Finset.mem_Ico.mpr ⟨by wr_omega, hv⟩)
    · intro hv
      obtain ⟨w, hw, hadj⟩ := heach v hv
      exact ⟨lt_of_lt_of_le hv hn, fun hu => Nat.not_le_of_lt hv (Finset.mem_Ico.mp hu).1,
        w, hw, hadj⟩
  · ext v
    change v ∈ Finset.Ico (N c).length child.n ∪ Finset.range (N c).length ↔ v ∈ Finset.range child.n
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
    wr_omega
  · rw [Finset.disjoint_left]
    intro v hv hu
    exact Nat.not_le_of_lt (Finset.mem_range.mp hu) (Finset.mem_Ico.mp hv).1

/-- Write the local boundary indices and the private bits for a child of Grow. -/
wram_def initGrowChild (rangeP fillP : ℕ) (a, bits, boundary, numPrivate) {
  tmp := rangeP(a, boundary)
  tmp := fillP(bits + boundary, numPrivate, 1)
  return 0
}

def initGrowChildSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (b, u) args => ⨆ (a : ℕ) (p : ℕ),
    ⌜args = [a, p, b, u] ∧ 1 < 2 ^ w ∧ a + b < 2 ^ w ∧ p + b + u < 2 ^ w⌝ *
    Assn.free a b * Assn.free p (b + u)
  post := fun (b, u) args v => ⨆ (a : ℕ) (p : ℕ),
    ⌜args = [a, p, b, u] ∧ v = 0⌝ *
    Assn.list a (List.range b) * Assn.list p (growChildBits b u)

/-- A child call's boundary list and bits take time linear in the child order. -/
theorem initGrowChild_meets {w : ℕ} {p : Program} {f rangeP fillP : ℕ}
    (hp : p.procs[f]? = some (initGrowChild rangeP fillP))
    (hr : p.procs[rangeP]? = some ordInitRange)
    (hf : p.procs[fillP]? = some WordRAM.Std.fill) :
    Meets w p f ((initGrowChildSpec w).withCost fun x _ => 25 * x.1 + 14 * x.2 + 75) := by
  have hRange := ordInitRange_meets (w := w) hr
  have hFill := WordRAM.Std.fill_meets (w := w) hf
  sep_enter ⟨b, u⟩ with hw ha hbits
  sep_apply Assn.free_add p_1 b u
  sep_apply (show Assn.free a b = Assn.list a (List.replicate b 0) from rfl)
  sep_apply (show Assn.free (p_1 + b) u = Assn.list (p_1 + b) (List.replicate u 0) from rfl)
  sep_step from (List.replicate b 0)
  sep_step from (List.replicate u 0, 1)
  simp only [List.length_replicate]
  have hmerge : Assn.list p_1 (growChildBits b u) =
      Assn.list p_1 (List.replicate b 0) * Assn.list (p_1 + b) (List.replicate u 1) := by
    rw [growChildBits, Assn.list_append, List.length_replicate]
  sep_apply hmerge.symm
  sep_run

/-- The shared table gives each child vertex its index in the boundary-first list. -/
theorem growChild_localIds {lid bs vs : List ℕ}
    (hb : bs.Nodup) (hv : vs.Nodup) (hd : List.Disjoint bs vs)
    (hbl : ∀ v ∈ bs, v < lid.length) (hvl : ∀ v ∈ vs, v < lid.length) :
    ∀ v ∈ bs ++ vs,
      (setIdsStep (setIdsStep lid bs 0 bs.length) vs bs.length vs.length).getD v 0 =
        (bs ++ vs).idxOf v := by
  let first := setIdsStep lid bs 0 bs.length
  have hvl' : ∀ v ∈ vs, v < first.length := by
    simpa [first, length_setIdsStep] using hvl
  intro v hm
  rcases List.mem_append.mp hm with hm | hm
  · have hnot : v ∉ vs := fun h => hd hm h
    have hi := List.idxOf_lt_length_of_mem hm
    have h₁ := setIdsStep_getD_mem (base := 0) hb hbl le_rfl hi
    rw [getD_idxOf_of_mem hm, Nat.zero_add] at h₁
    rw [setIdsStep_getD_notMem hvl' le_rfl hnot, List.idxOf_append_of_mem hm]
    exact h₁
  · have hnot : v ∉ bs := fun h => hd h hm
    have hi := List.idxOf_lt_length_of_mem hm
    have h₂ := setIdsStep_getD_mem (base := bs.length) hv hvl' le_rfl hi
    rw [getD_idxOf_of_mem hm] at h₂
    rw [List.idxOf_append_of_notMem hnot]
    exact h₂

/-- The component scan supplies the hypotheses for the child ID table update. -/
theorem growChild_bucketLocalIds {J : Graph} {P : Finset ℕ} {L lid : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ}
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count)
    (hlid : lid.length = J.n) :
    let bs := N c
    let vs := pieceVerts L J.n count c
    let ids := setIdsStep (setIdsStep lid bs 0 bs.length) vs bs.length vs.length
    ids.length = J.n ∧ ∀ v ∈ bs ++ vs, ids.getD v 0 = (bs ++ vs).idxOf v := by
  dsimp
  refine ⟨by simp only [length_setIdsStep, hlid], ?_⟩
  have hN := h.2.2.2.2.2.2.2 c hc
  have hv (v : ℕ) (hm : v ∈ pieceVerts L J.n count c) :=
    (mem_pieceVerts_iff L J.n count hc).mp hm
  apply growChild_localIds hN.1 (pieceVerts_nodup L J.n count hc)
  · intro v hnv hvv
    obtain ⟨hvn, hvc⟩ := hv v hvv
    have hvP := (hN.2 v).mp hnv |>.2.1
    have hn := h.2.2.1 v hvn hvP
    have hcount := h.2.1
    wr_omega
  · intro v hm
    exact hlid.symm ▸ ((hN.2 v).mp hm).1
  · intro v hm
    exact hlid.symm ▸ (hv v hm).1

/-- The graph writer only reads IDs of vertices in its child bucket. -/
theorem growChild_bucketEdgeEndpoints {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (hJ : J.IsSimple)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count) :
    ∀ j ∈ pieceEdgeIds J L count c, j < J.m ∧
      (J.edges.getD j (0, 0)).1 ∈ N c ++ pieceVerts L J.n count c ∧
      (J.edges.getD j (0, 0)).2 ∈ N c ++ pieceVerts L J.n count c := by
  intro j hj
  let V := N c ++ pieceVerts L J.n count c
  let e := J.edges.getD j (0, 0)
  have hm : (V.idxOf e.1, V.idxOf e.2) ∈ (bucketPieceGraph J L N count c).edges :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  have hv : V.idxOf e.1 < V.length ∧ V.idxOf e.2 < V.length :=
    (grow_bucket_isSimple hJ h hc).1 _ hm
  exact ⟨((mem_pieceEdgeIds_iff J L count hc).mp hj).1,
    List.idxOf_lt_length_iff.mp hv.1, List.idxOf_lt_length_iff.mp hv.2⟩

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
