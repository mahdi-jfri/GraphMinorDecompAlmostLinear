module

public import MinorDecomp.Folio.GenericToTableScan
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Generic-Folio Chunk Reconstruction & Dedup Helpers (`GenericToTableRecon`)

Second stage of converting `IsGenericFolioOutput` into `IsFolioTable`:
1. `emitChunkEdgesProg` / `emitChunkEdges_meets`: emits normalized join-edge pairs into `rowBuf`.
2. `reconstructOneChunkProg` / `reconstructOneChunk_meets`: reconstructs one concrete row `R`
   from an encoded witness chunk `W.encode`.
3. Pure deduplication & cost helpers (`genericDedupStep`, `genericDedupStep_props`,
   `witnessChunks_unique`, `genericDedupStep_encode_le`, `scanRowInSrcCost_le_gt`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `emitChunkEdgesProg` -/

/-- Pure reconstructed edge list from `(G, brOf, jEdges)`. -/
def reconChunkEdges (G : Graph) (brOf jEdges : List ℕ) : List (ℕ × ℕ) :=
  jEdges.map fun eid =>
    let e := G.edges.getD eid (0, 0)
    let b1 := brOf.getD e.1 0
    let b2 := brOf.getD e.2 0
    (min b1 b2, max b1 b2)

wram_def emitChunkEdgesProg (gPtr, brOfPtr, jPtr, rowBuf) {
  rM := mem[jPtr]
  mem[rowBuf + 1] := rM
  j := 0
  while j < rM {
    eid := mem[jPtr + 1 + j]
    u := mem[gPtr + 2 + eid + eid]
    v := mem[gPtr + 2 + eid + eid + 1]
    bu := mem[brOfPtr + u]
    bv := mem[brOfPtr + v]
    if bv < bu {
      mem[rowBuf + 2 + j + j] := bv
      mem[rowBuf + 2 + j + j + 1] := bu
    } else {
      mem[rowBuf + 2 + j + j] := bu
      mem[rowBuf + 2 + j + j + 1] := bv
    }
    j := j + 1
  }
  return jPtr + 1 + rM
}

def emitChunkEdgesSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ) where
  pre := fun (G, brOf, jEdges, cap) args =>
    ⨆ (gPtr : ℕ) (brOfPtr : ℕ) (jPtr : ℕ) (rowBuf : ℕ),
    ⌜args = [gPtr, brOfPtr, jPtr, rowBuf] ∧
      G.IsValid ∧ brOf.length = G.n ∧
      (∀ eid ∈ jEdges, eid < G.m) ∧
      2 + 2 * jEdges.length ≤ cap ∧
      gPtr + G.encode.length < 2 ^ w ∧
      brOfPtr + G.n < 2 ^ w ∧
      jPtr + (encList jEdges).length < 2 ^ w ∧
      rowBuf + cap < 2 ^ w ∧
      2 * G.m + 4 < 2 ^ w ∧ 2 * jEdges.length + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list brOfPtr brOf *
    Assn.list jPtr (encList jEdges) *
    Assn.block rowBuf cap
  post := fun (G, brOf, jEdges, cap) args endJ =>
    ⨆ (gPtr : ℕ) (brOfPtr : ℕ) (jPtr : ℕ) (rowBuf : ℕ) (r0 : ℕ),
    ⌜args = [gPtr, brOfPtr, jPtr, rowBuf] ∧
      endJ = jPtr + (encList jEdges).length⌝ *
    Assn.list gPtr G.encode *
    Assn.list brOfPtr brOf *
    Assn.list jPtr (encList jEdges) *
    (rowBuf ↦ r0) *
    (rowBuf + 1 ↦ jEdges.length) *
    Assn.list (rowBuf + 2) (edgeCells (reconChunkEdges G brOf jEdges)) *
    Assn.block (rowBuf + 2 + 2 * jEdges.length) (cap - (2 + 2 * jEdges.length))

def emitChunkEdgesCost (rM : ℕ) : ℕ := 90 * rM + 70

private lemma edgeCells_append_one_gt (ps : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    edgeCells (ps ++ [p]) = edgeCells ps ++ [p.1, p.2] := by
  simp [edgeCells, List.flatMap_append]

private lemma graph_encode_edge_get {G : Graph} {eid : ℕ} (heid : eid < G.m) :
    G.encode[eid + eid + 2]'(by rw [show G.encode.length = 2 + 2 * G.m by simp [Graph.encode, encPairs, Graph.m]; wr_omega]; wr_omega) =
      (G.edges.getD eid (0, 0)).1 ∧
    G.encode[eid + eid + 3]'(by rw [show G.encode.length = 2 + 2 * G.m by simp [Graph.encode, encPairs, Graph.m]; wr_omega]; wr_omega) =
      (G.edges.getD eid (0, 0)).2 := by
  have hec : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (edgeCells es).getD (k + k) 0 = (es.getD k (0, 0)).1 ∧
      (edgeCells es).getD (k + k + 1) 0 = (es.getD k (0, 0)).2 := by
    intro es; induction es with
    | nil => intro k hk; simp at hk
    | cons e t ih =>
      intro k hk
      cases k with
      | zero => simp [edgeCells]
      | succ k =>
        have hk' : k < t.length := by simpa using hk
        obtain ⟨ha, hb⟩ := ih k hk'
        have hcons : edgeCells (e :: t) = e.1 :: e.2 :: edgeCells t := by simp [edgeCells]
        rw [hcons, List.getD_cons_succ]
        constructor
        · rw [show (k + 1) + (k + 1) = (k + k + 1) + 1 by wr_omega, List.getD_cons_succ, List.getD_cons_succ]; exact ha
        · rw [show (k + 1) + (k + 1) + 1 = (k + k + 1 + 1) + 1 by wr_omega, List.getD_cons_succ, List.getD_cons_succ]; exact hb
  obtain ⟨ha, hb⟩ := hec G.edges eid heid
  have hg_eq : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  constructor
  · rw [← List.getD_eq_getElem _ 0, hg_eq, show eid + eid + 2 = (eid + eid + 1) + 1 by wr_omega,
      List.getD_cons_succ, List.getD_cons_succ]; exact ha
  · rw [← List.getD_eq_getElem _ 0, hg_eq, show eid + eid + 3 = (eid + eid + 1 + 1) + 1 by wr_omega,
      List.getD_cons_succ, List.getD_cons_succ]; exact hb

private lemma emitChunkEdges_rejoin_pair (rowBuf j a b : ℕ) (ec : List ℕ) (hec : ec.length = 2 * j) :
    Assn.list (rowBuf + 2) ec * ((rowBuf + 2 + j + j ↦ a) * (rowBuf + 2 + j + j + 1 ↦ b)) =
    Assn.list (rowBuf + 2) (ec ++ [a, b]) := by
  have h1 : rowBuf + 2 + j + j = rowBuf + 2 + 2 * j := by wr_omega
  have h2 : (rowBuf + 2 + j + j ↦ a) * (rowBuf + 2 + j + j + 1 ↦ b) =
      Assn.list (rowBuf + 2 + 2 * j) [a, b] := by
    simp only [Assn.list, mul_one, h1]
  rw [h2, Assn.list_append, hec]

theorem emitChunkEdges_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some emitChunkEdgesProg) :
    Meets w prog f ((emitChunkEdgesSpec w).withCost fun x _ => emitChunkEdgesCost x.2.2.1.length) := by
  sep_enter ⟨G, brOf, jEdges, cap⟩ with hG hbrLen hjLt hcap hgW hbrW hjW hrW hmW h2jW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList jEdges).length = 1 + jEdges.length := by simp [encList]; wr_omega
  have hg_len : G.encode.length = 2 + 2 * G.m := by
    simp [Graph.encode, encPairs, Graph.m]; wr_omega
  sep_apply (show Assn.block rowBuf cap =
      Assn.block rowBuf 2 *
      Assn.block (rowBuf + 2) (2 * jEdges.length) *
      Assn.block (rowBuf + 2 + 2 * jEdges.length) (cap - (2 + 2 * jEdges.length)) by
    rw [show rowBuf + 2 + 2 * jEdges.length = rowBuf + (2 + 2 * jEdges.length) by wr_omega,
      ← Assn.block_add, ← Assn.block_add]; congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list gPtr G.encode, Assn.list brOfPtr brOf, Assn.list jPtr (encList jEdges)])
    (post := [Assn.block (rowBuf + 2) (2 * jEdges.length),
      Assn.block (rowBuf + 2 + 2 * jEdges.length) (cap - (2 + 2 * jEdges.length))]) fun hdr0 hhdr0 => ?_
  simp only [List.cons_append, List.nil_append]
  rcases List.length_eq_two.mp hhdr0 with ⟨r0, r1, hhdr_eq⟩
  subst hhdr_eq
  sep_step -- rM := mem[jPtr]
  have hrM_eq : rM = jEdges.length := ‹rM = _›
  subst hrM_eq
  sep_step -- mem[rowBuf + 1] := rM
  sep_step -- j := 0
  sep_apply (show Assn.block (rowBuf + 2) (2 * jEdges.length) =
      Assn.list (rowBuf + 2) [] *
      Assn.block (rowBuf + 2 + 2 * 0) (2 * jEdges.length - 2 * 0) by
    simp [Assn.list_nil])
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let j := st.1; let eid_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2.1
      let bu_ := st.2.2.2.2.1; let bv_ := st.2.2.2.2.2.1; let ec := st.2.2.2.2.2.2
      ⟨[gPtr, brOfPtr, jPtr, rowBuf, jEdges.length, j, eid_, u_, v_, bu_, bv_],
       j ≤ jEdges.length ∧ ec = edgeCells (reconChunkEdges G brOf (jEdges.take j)),
       90 * (jEdges.length - j) + 20,
       [Assn.list gPtr G.encode, Assn.list brOfPtr brOf, Assn.list jPtr (encList jEdges),
        Assn.list rowBuf [r0, jEdges.length],
        Assn.list (rowBuf + 2) ec,
        Assn.block (rowBuf + 2 + 2 * j) (2 * jEdges.length - 2 * j),
        Assn.block (rowBuf + 2 + 2 * jEdges.length) (cap - (2 + 2 * jEdges.length))]⟩)
    (fun st => jEdges.length - st.1)
    from (0, 0, 0, 0, 0, 0, [])
    with ⟨j, eid_, u_, v_, bu_, bv_, ec⟩
  · have hj_lt : j < jEdges.length := by wr_omega
    wr_set eid := jEdges[j]'hj_lt
    have heid_lt : eid < G.m := hjLt eid (List.getElem_mem hj_lt)
    have he_lt := hG (G.edges[eid]'heid_lt) (List.getElem_mem heid_lt)
    have he_get : G.edges.getD eid (0, 0) = G.edges[eid]'heid_lt := List.getD_eq_getElem _ _ heid_lt
    have he1_lt : (G.edges.getD eid (0, 0)).1 < G.n := he_get ▸ he_lt.1
    have he2_lt : (G.edges.getD eid (0, 0)).2 < G.n := he_get ▸ he_lt.2
    have hge := graph_encode_edge_get heid_lt
    have hbu_get : brOf[(G.edges.getD eid (0, 0)).1]'(by wr_omega) = brOf.getD (G.edges.getD eid (0, 0)).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hbv_get : brOf[(G.edges.getD eid (0, 0)).2]'(by wr_omega) = brOf.getD (G.edges.getD eid (0, 0)).2 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hec_len_j : ec.length = 2 * j := by
      rw [hinv_1, length_edgeCells]; simp [reconChunkEdges]; wr_omega
    sep_apply (show Assn.block (rowBuf + 2 + 2 * j) (2 * jEdges.length - 2 * j) =
        Assn.block (rowBuf + 2 + 2 * j) 2 *
        Assn.block (rowBuf + 2 + 2 * (j + 1)) (2 * jEdges.length - 2 * (j + 1)) by
      rw [show rowBuf + 2 + 2 * (j + 1) = (rowBuf + 2 + 2 * j) + 2 by wr_omega, ← Assn.block_add]
      congr 1; wr_omega)
    refine se_unpack_block
      (pre := [Assn.list gPtr G.encode, Assn.list brOfPtr brOf, Assn.list jPtr (encList jEdges),
        Assn.list rowBuf [r0, jEdges.length], Assn.list (rowBuf + 2) ec])
      (post := [Assn.block (rowBuf + 2 + 2 * (j + 1)) (2 * jEdges.length - 2 * (j + 1)),
        Assn.block (rowBuf + 2 + 2 * jEdges.length) (cap - (2 + 2 * jEdges.length))]) fun two0 htwo0 => ?_
    simp only [List.cons_append, List.nil_append]
    rcases List.length_eq_two.mp htwo0 with ⟨c0, c1, htwo_eq⟩
    subst htwo_eq
    sep_step -- eid
    have heid_eq : eid_1 = eid := by simpa [encList, eid] using ‹eid_1 = _›
    subst heid_eq
    sep_step -- u
    have hu_eq : u = (G.edges.getD eid (0, 0)).1 := by rw [← hge.1]; exact ‹u = _›
    subst hu_eq
    sep_step -- v
    have hv_eq : v = (G.edges.getD eid (0, 0)).2 := by rw [← hge.2]; exact ‹v = _›
    subst hv_eq
    sep_step -- bu
    have hbu_eq : bu = brOf.getD (G.edges.getD eid (0, 0)).1 0 := by rw [← hbu_get]; exact ‹bu = _›
    subst hbu_eq
    sep_step -- bv
    have hbv_eq : bv = brOf.getD (G.edges.getD eid (0, 0)).2 0 := by rw [← hbv_get]; exact ‹bv = _›
    subst hbv_eq
    wr_set b1 := brOf.getD (G.edges.getD eid (0, 0)).1 0
    wr_set b2 := brOf.getD (G.edges.getD eid (0, 0)).2 0
    have htake_succ : reconChunkEdges G brOf (jEdges.take (j + 1)) =
        reconChunkEdges G brOf (jEdges.take j) ++ [(min b1 b2, max b1 b2)] := by
      unfold reconChunkEdges
      rw [List.take_succ_eq_append_getElem hj_lt, List.map_append, List.map_singleton]
    sep_apply (show Assn.list (rowBuf + 2 + 2 * j) [c0, c1] =
        (rowBuf + 2 + j + j ↦ c0) * (rowBuf + 2 + j + j + 1 ↦ c1) by
      simp only [Assn.list, mul_one]
      have h1 : rowBuf + 2 + 2 * j = rowBuf + 2 + j + j := by wr_omega
      rw [h1])
    sep_step -- if bv < bu
    · have hgt : b2 ≤ b1 := by wr_omega
      sep_step -- mem[rowBuf + 2 + j + j] := bv
      sep_step -- reassoc
      sep_step -- mem[rowBuf + 2 + j + j + 1] := bu
      have hecNext_eq : ec ++ [b2, b1] = edgeCells (reconChunkEdges G brOf (jEdges.take (j + 1))) := by
        rw [htake_succ, min_eq_right hgt, max_eq_left hgt, edgeCells_append_one_gt, ← hinv_1]
      sep_apply (emitChunkEdges_rejoin_pair rowBuf j b2 b1 ec hec_len_j)
      sep_step -- j := j + 1
    · have hle : b1 ≤ b2 := by wr_omega
      sep_step -- mem[rowBuf + 2 + j + j] := bu
      sep_step -- reassoc
      sep_step -- mem[rowBuf + 2 + j + j + 1] := bv
      have hecNext_eq : ec ++ [b1, b2] = edgeCells (reconChunkEdges G brOf (jEdges.take (j + 1))) := by
        rw [htake_succ, min_eq_left hle, max_eq_right hle, edgeCells_append_one_gt, ← hinv_1]
      sep_apply (emitChunkEdges_rejoin_pair rowBuf j b1 b2 ec hec_len_j)
      sep_step -- j := j + 1
  · have hjeq : j = jEdges.length := by wr_omega
    subst hjeq
    have hec_full : ec = edgeCells (reconChunkEdges G brOf jEdges) := by
      simpa [List.take_length] using hinv_1
    subst hec_full
    sep_apply (show Assn.list rowBuf [r0, jEdges.length] = (rowBuf ↦ r0) * (rowBuf + 1 ↦ jEdges.length) by
      simp [Assn.list])
    sep_step -- return jPtr + 1 + rM
    rw [Nat.sub_self, Assn.block_zero, mul_one]; sep_entail
  · unfold emitChunkEdgesCost; push_cast; wr_omega

/-! ## Section 2: `reconstructOneChunkProg` -/

/-- Reconstructs `R = reconstructRowFromWitness G X W.branches W.joinEdges` from an encoded
witness chunk `W.encode` at `chunkPtr`, writing `R.encode` at `rowBuf`, writing
`rowBuf + R.encode.length` to `endRowCell`, and returning `chunkPtr + W.encode.length`. -/
wram_def reconstructOneChunkProg (scanBrP skipEncP emitEdP copyP : ℕ)
    (gPtr, a, xIdxPtr, brOfPtr, chunkPtr, rowBuf, lblTmp, endRowCell) {
  tPtr := scanBrP(a, xIdxPtr, brOfPtr, chunkPtr, lblTmp, endRowCell)
  lblEnd := mem[endRowCell]
  lblLen := lblEnd - lblTmp
  jPtr := skipEncP(tPtr)
  nextChunk := emitEdP(gPtr, brOfPtr, jPtr, rowBuf)
  rN := mem[chunkPtr]
  rM := mem[jPtr]
  mem[rowBuf] := rN
  x := copyP(lblTmp, rowBuf + 2 + rM + rM, lblLen)
  mem[endRowCell] := rowBuf + 2 + rM + rM + lblLen
  return nextChunk
}

def reconstructOneChunkSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × RowWitness × ℕ × ℕ) where
  pre := fun (G, X, xIdx, brOf, W, rowCap, lblCap) args =>
    ⨆ (gPtr : ℕ) (xIdxPtr : ℕ) (brOfPtr : ℕ) (chunkPtr : ℕ) (rowBuf : ℕ) (lblTmp : ℕ) (endRowCell : ℕ),
    ⌜args = [gPtr, X.length, xIdxPtr, brOfPtr, chunkPtr, rowBuf, lblTmp, endRowCell] ∧
      G.IsValid ∧ xIdx.length = G.n ∧ brOf.length = G.n ∧
      (∀ v < G.n, xIdx.getD v 0 = if v ∈ X then X.idxOf v else X.length) ∧
      (∀ u < W.branches.length, ∀ v ∈ W.branches.getD u [], v < G.n) ∧
      (∀ u < W.branches.length, ∀ u' < W.branches.length, u ≠ u' →
        Disjoint (W.branches.getD u []).toFinset (W.branches.getD u' []).toFinset) ∧
      (∀ eid ∈ W.joinEdges, eid < G.m ∧
        (∃ u₁ < W.branches.length, (G.edges.getD eid (0, 0)).1 ∈ W.branches.getD u₁ []) ∧
        (∃ u₂ < W.branches.length, (G.edges.getD eid (0, 0)).2 ∈ W.branches.getD u₂ [])) ∧
      (encLists (W.branches.map (chunkBranchLabel X))).length ≤ lblCap ∧
      (reconstructRowFromWitness G X W.branches W.joinEdges).encode.length ≤ rowCap ∧
      gPtr + G.encode.length < 2 ^ w ∧
      xIdxPtr + G.n < 2 ^ w ∧ brOfPtr + G.n < 2 ^ w ∧
      chunkPtr + W.encode.length < 2 ^ w ∧
      rowBuf + rowCap < 2 ^ w ∧ lblTmp + lblCap < 2 ^ w ∧ endRowCell + 1 < 2 ^ w ∧
      W.encode.length + 2 < 2 ^ w ∧ 2 * G.m + 4 < 2 ^ w ∧
      2 * W.joinEdges.length + 4 < 2 ^ w ∧ X.length + 2 < 2 ^ w ∧
      W.branchTrees.length + 2 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr brOf *
    Assn.list chunkPtr W.encode *
    Assn.block rowBuf rowCap *
    Assn.block lblTmp lblCap *
    Assn.block endRowCell 1
  post := fun (G, X, xIdx, brOf, W, rowCap, lblCap) args nextChunk =>
    ⨆ (gPtr : ℕ) (xIdxPtr : ℕ) (brOfPtr : ℕ) (chunkPtr : ℕ) (rowBuf : ℕ) (lblTmp : ℕ) (endRowCell : ℕ),
    let R := reconstructRowFromWitness G X W.branches W.joinEdges
    ⌜args = [gPtr, X.length, xIdxPtr, brOfPtr, chunkPtr, rowBuf, lblTmp, endRowCell] ∧
      nextChunk = chunkPtr + W.encode.length⌝ *
    Assn.list gPtr G.encode *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr (setAllBranchOwners W.branches W.branches.length brOf) *
    Assn.list chunkPtr W.encode *
    Assn.list rowBuf R.encode *
    Assn.block (rowBuf + R.encode.length) (rowCap - R.encode.length) *
    Assn.block lblTmp lblCap *
    (endRowCell ↦ rowBuf + R.encode.length)

def reconstructOneChunkCost (X : List ℕ) (W : RowWitness) : ℕ :=
  scanChunkBranchesCost W.branches +
  rmSkipEncListsCost W.branchTrees.length +
  emitChunkEdgesCost W.joinEdges.length +
  18 * (encLists (W.branches.map (chunkBranchLabel X))).length + 120

private lemma branchOwner_eq_of_mem_disj {brVerts : List (List ℕ)}
    (hdisj : ∀ u < brVerts.length, ∀ u' < brVerts.length, u ≠ u' →
      Disjoint (brVerts.getD u []).toFinset (brVerts.getD u' []).toFinset)
    {u v : ℕ} (hu : u < brVerts.length) (hv : v ∈ brVerts.getD u []) :
    branchOwner brVerts v = u := by
  unfold branchOwner
  cases hf : (List.range brVerts.length).find? (fun k => decide (v ∈ brVerts.getD k [])) with
  | none =>
    exfalso; have := List.find?_eq_none.mp hf u (List.mem_range.mpr hu); exact absurd hv (by simpa using this)
  | some k =>
    have hk_lt : k < brVerts.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hk_v : v ∈ brVerts.getD k [] := of_decide_eq_true (by simpa using List.find?_some hf)
    simp only [Option.getD_some]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj k hk_lt u hu hne) (List.mem_toFinset.mpr hk_v) (List.mem_toFinset.mpr hv)

theorem reconstructOneChunk_meets {w : ℕ} {prog : Program} {f scanBrP skipEncP emitEdP copyP : ℕ}
    (hp : prog.procs[f]? = some (reconstructOneChunkProg scanBrP skipEncP emitEdP copyP))
    (hscan : Meets w prog scanBrP ((scanChunkBranchesSpec w).withCost fun x _ =>
      scanChunkBranchesCost x.2.2.2.2.1))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (hemit : Meets w prog emitEdP ((emitChunkEdgesSpec w).withCost fun x _ => emitChunkEdgesCost x.2.2.1.length))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)) :
    Meets w prog f ((reconstructOneChunkSpec w).withCost fun x _ =>
      reconstructOneChunkCost x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨G, X, xIdx, brOf0, W, rowCap, lblCap⟩ with
    hG hxiLen hbrLen hxiSpec hbv hdisj hje hlblCap hrowCap hgW hxiW hbrW hcW hrW hlW heW hw2W h2mW h2jW haW htrW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set R := reconstructRowFromWitness G X W.branches W.joinEdges
  wr_set lbls := W.branches.map (chunkBranchLabel X)
  have hR_lbl : R.labels = lbls := rfl
  have hW_enc : W.encode = encLists W.branches ++ encLists W.branchTrees ++ encList W.joinEdges := rfl
  have hW_len : W.encode.length = (encLists W.branches).length + (encLists W.branchTrees).length + (encList W.joinEdges).length := by
    rw [hW_enc, List.length_append, List.length_append]
  have hW_rejoin : Assn.list chunkPtr (encLists W.branches) *
      Assn.list (chunkPtr + (encLists W.branches).length) (encLists W.branchTrees) *
      Assn.list (chunkPtr + (encLists W.branches).length + (encLists W.branchTrees).length) (encList W.joinEdges) =
      Assn.list chunkPtr W.encode := by
    rw [hW_enc, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
  have hR_enc_len : R.encode.length = 2 + 2 * W.joinEdges.length + (encLists lbls).length := by
    have hfm : ∀ es : List (ℕ × ℕ), (List.flatMap (fun e => [e.1, e.2]) es).length = 2 * es.length := fun es => by
      induction es with | nil => simp | cons _ t ih => simp [ih]; wr_omega
    have h1 : R.encode.length = 2 + 2 * R.graph.edges.length + (encLists R.labels).length := by
      unfold ConcreteRow.encode Graph.encode encPairs
      rw [List.length_append, List.length_cons, List.length_cons, hfm]; wr_omega
    have h2 : R.graph.edges.length = W.joinEdges.length := by simp [R, reconstructRowFromWitness]
    rw [h1, h2, hR_lbl]
  have hWbr_pos : 1 ≤ (encLists W.branches).length := by simp [encLists]
  have hWje_pos : 1 ≤ (encList W.joinEdges).length := by simp [encList]
  have hbrSliceW : chunkPtr + (encLists W.branches).length < 2 ^ w := by wr_omega
  have htrSliceW : chunkPtr + (encLists W.branches).length + (encLists W.branchTrees).length < 2 ^ w := by wr_omega
  have hjeSliceW : chunkPtr + (encLists W.branches).length + (encLists W.branchTrees).length + (encList W.joinEdges).length < 2 ^ w := by wr_omega
  have hbrLenW : (encLists W.branches).length + 2 < 2 ^ w := by wr_omega
  sep_apply hW_rejoin.symm
  sep_step from (G.n, X, xIdx, brOf0, W.branches, lblCap) -- tPtr := scanBrP(...)
  wr_set brOf1 := setAllBranchOwners W.branches W.branches.length brOf0
  have hbr1_len : brOf1.length = G.n := by rw [setAllBranchOwners_length, hbrLen]
  sep_step -- lblEnd := mem[endRowCell]
  sep_step -- lblLen := lblEnd - lblTmp
  have hlblLen_eq : lblEnd - lblTmp = (encLists lbls).length := by rw [‹lblEnd = _›]; dsimp only [lbls]; wr_omega
  sep_step from W.branchTrees -- jPtr := skipEncP(tPtr)
  sep_step from (G, brOf1, W.joinEdges, rowCap) -- nextChunk := emitEdP(...)
  sep_step -- rN := mem[chunkPtr]
  have hrN_eq : rN = W.branches.length := by simpa [encLists] using ‹rN = _›
  subst hrN_eq
  sep_step -- rM := mem[jPtr]
  have hrM_eq : rM = W.joinEdges.length := by simpa [encList] using ‹rM = _›
  subst hrM_eq
  sep_step -- mem[rowBuf] := rN
  sep_apply (show Assn.block (rowBuf + 2 + 2 * W.joinEdges.length) (rowCap - (2 + 2 * W.joinEdges.length)) =
      Assn.block (rowBuf + 2 + W.joinEdges.length + W.joinEdges.length) (encLists lbls).length *
      Assn.block (rowBuf + R.encode.length) (rowCap - R.encode.length) by
    have h1 : rowBuf + 2 + 2 * W.joinEdges.length = rowBuf + 2 + W.joinEdges.length + W.joinEdges.length := by wr_omega
    have h2 : rowBuf + R.encode.length = (rowBuf + 2 + W.joinEdges.length + W.joinEdges.length) + (encLists lbls).length := by wr_omega
    rw [h1, h2, ← Assn.block_add]; congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list xIdxPtr xIdx, Assn.list chunkPtr (encLists W.branches),
      Assn.list lblTmp (encLists (W.branches.map (chunkBranchLabel X))),
      Assn.block (lblTmp + (encLists (W.branches.map (chunkBranchLabel X))).length)
        (lblCap - (encLists (W.branches.map (chunkBranchLabel X))).length),
      endRowCell ↦ lblTmp + (encLists (W.branches.map (chunkBranchLabel X))).length,
      Assn.list tPtr (encLists W.branchTrees), Assn.list gPtr G.encode, Assn.list brOfPtr brOf1,
      Assn.list jPtr (encList W.joinEdges), rowBuf ↦ W.branches.length, rowBuf + 1 ↦ W.joinEdges.length,
      Assn.list (rowBuf + 2) (edgeCells (reconChunkEdges G brOf1 W.joinEdges))])
    (post := [Assn.block (rowBuf + R.encode.length) (rowCap - R.encode.length)]) fun dst0 hdst0 => ?_
  simp only [List.cons_append, List.nil_append]
  have hdstW : rowBuf + 2 + W.joinEdges.length + W.joinEdges.length + (encLists lbls).length < 2 ^ w := by wr_omega
  have hlblW : lblTmp + (encLists lbls).length < 2 ^ w := by wr_omega
  sep_step from (encLists lbls, dst0) -- copyP
  sep_step -- mem[endRowCell] := rowBuf + 2 + rM + rM + lblLen
  sep_apply hW_rejoin
  have hedges_eq : reconChunkEdges G brOf1 W.joinEdges = R.graph.edges := by
    simp only [reconChunkEdges, R, reconstructRowFromWitness]
    refine List.map_congr_left fun eid heid => ?_
    obtain ⟨_, ⟨u₁, hu₁, hm₁⟩, ⟨u₂, hu₂, hm₂⟩⟩ := hje eid heid
    have hb1 : brOf1.getD (G.edges.getD eid (0, 0)).1 0 = u₁ :=
      setAllBranchOwners_getD (fun u hu v hv => by rw [hbrLen]; exact hbv u hu v hv) hdisj le_rfl hu₁ hm₁
    have hb2 : brOf1.getD (G.edges.getD eid (0, 0)).2 0 = u₂ :=
      setAllBranchOwners_getD (fun u hu v hv => by rw [hbrLen]; exact hbv u hu v hv) hdisj le_rfl hu₂ hm₂
    have ho1 : branchOwner W.branches (G.edges.getD eid (0, 0)).1 = u₁ := branchOwner_eq_of_mem_disj hdisj hu₁ hm₁
    have ho2 : branchOwner W.branches (G.edges.getD eid (0, 0)).2 = u₂ := branchOwner_eq_of_mem_disj hdisj hu₂ hm₂
    rw [hb1, hb2, ho1, ho2]
  sep_apply (show (rowBuf ↦ W.branches.length) * (rowBuf + 1 ↦ W.joinEdges.length) *
      Assn.list (rowBuf + 2) (edgeCells (reconChunkEdges G brOf1 W.joinEdges)) *
      Assn.list (rowBuf + 2 + W.joinEdges.length + W.joinEdges.length) (encLists lbls) =
      Assn.list rowBuf R.encode by
    rw [hedges_eq]
    have h1 : (rowBuf ↦ W.branches.length) * (rowBuf + 1 ↦ W.joinEdges.length) =
        Assn.list rowBuf [W.branches.length, W.joinEdges.length] := by simp [Assn.list]
    have h2 : R.encode = ([W.branches.length, W.joinEdges.length] ++ edgeCells R.graph.edges) ++ encLists lbls := by
      simp [ConcreteRow.encode, Graph.encode, encPairs, edgeCells, R, reconstructRowFromWitness, lbls]; rfl
    have hec_len : (edgeCells R.graph.edges).length = 2 * W.joinEdges.length := by
      rw [length_edgeCells]; simp [R, reconstructRowFromWitness]; wr_omega
    rw [h1, h2, Assn.list_append, Assn.list_append, List.length_append, hec_len]
    simp only [List.length_cons, List.length_nil]
    congr 1; congr 1; wr_omega)
  sep_apply (show Assn.list lblTmp (encLists lbls) * Assn.block (lblTmp + (encLists lbls).length) (lblCap - (encLists lbls).length) ≤
      Assn.block lblTmp lblCap by
    calc Assn.list lblTmp (encLists lbls) * Assn.block (lblTmp + (encLists lbls).length) (lblCap - (encLists lbls).length)
        ≤ Assn.block lblTmp (encLists lbls).length * Assn.block (lblTmp + (encLists lbls).length) (lblCap - (encLists lbls).length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block lblTmp lblCap := by rw [← Assn.block_add, Nat.add_sub_cancel' hlblCap])
  sep_apply (show (endRowCell ↦ rowBuf + 2 + W.joinEdges.length + W.joinEdges.length + (encLists lbls).length) =
      (endRowCell ↦ rowBuf + R.encode.length) by congr 1; wr_omega)
  have hcr : (scanChunkBranchesCost W.branches : ℤ) + (rmSkipEncListsCost W.branchTrees.length : ℤ) +
      (emitChunkEdgesCost W.joinEdges.length : ℤ) + (18 * (encLists lbls).length + 12 : ℤ) + 80 ≤
      (reconstructOneChunkCost X W : ℤ) := by
    unfold reconstructOneChunkCost; dsimp only [lbls]; push_cast; wr_omega
  sep_step -- return nextChunk

/-! ## Section 3: Deduplication & Cost Helpers -/

/-- Pure deduplication fold over reconstructed `(R_i, W_i)` chunks. -/
def genericDedupStep (a : ℕ) (raw : List (ConcreteRow × RowWitness)) : ℕ → List (ConcreteRow × RowWitness)
  | 0 => []
  | k + 1 =>
    let acc := genericDedupStep a raw k
    let rw_k := raw.getD k (emptyConcreteRow, emptyRowWitness)
    if (acc.map Prod.fst).any (rowIsoCheck a rw_k.1) then acc else acc ++ [rw_k]

lemma rowIsoCheck_refl_valid {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a) :
    rowIsoCheck a R R = true := by
  have hR' : R.IsValid (List.range a).length := by simpa using hR
  simpa using (rowIsoCheck_eq_true_iff List.nodup_range hR' hR').mpr ⟨RowIso.refl _⟩

lemma rowIsoCheck_symm_valid {a : ℕ} {R₁ R₂ : ConcreteRow}
    (hR₁ : R₁.IsValid a) (hR₂ : R₂.IsValid a) :
    rowIsoCheck a R₁ R₂ = rowIsoCheck a R₂ R₁ := by
  have h1 : R₁.IsValid (List.range a).length := by simpa using hR₁
  have h2 : R₂.IsValid (List.range a).length := by simpa using hR₂
  apply Bool.eq_iff_iff.mpr
  have e1 := rowIsoCheck_eq_true_iff List.nodup_range h1 h2
  have e2 := rowIsoCheck_eq_true_iff List.nodup_range h2 h1
  simp only [List.length_range] at e1 e2
  rw [e1, e2]
  exact ⟨fun ⟨iso⟩ => ⟨iso.symm⟩, fun ⟨iso⟩ => ⟨iso.symm⟩⟩

theorem genericDedupStep_props {a : ℕ} {raw : List (ConcreteRow × RowWitness)}
    (hval : ∀ e ∈ raw, e.1.IsValid a) {k : ℕ} (hk : k ≤ raw.length) :
    let acc := genericDedupStep a raw k
    (∀ e ∈ acc, e ∈ raw.take k) ∧
    (∀ i (hi : i < acc.length) j (hj : j < acc.length), i < j →
      rowIsoCheck a (acc[i]'hi).1 (acc[j]'hj).1 = false) ∧
    (∀ r ∈ raw.take k, ∃ e ∈ acc, rowIsoCheck a r.1 e.1 = true) ∧
    acc.length ≤ k := by
  induction k with
  | zero =>
    refine ⟨fun _ h => by simp [genericDedupStep] at h,
      fun _ hi => by simp [genericDedupStep] at hi,
      fun _ h => by simp at h, by simp [genericDedupStep]⟩
  | succ k ih =>
    obtain ⟨hsub, hnd, hcov, hlen⟩ := ih (by wr_omega)
    wr_set acc := genericDedupStep a raw k
    have hk_lt : k < raw.length := by wr_omega
    wr_set rwk := raw[k]'hk_lt
    have hget : raw.getD k (emptyConcreteRow, emptyRowWitness) = rwk := List.getD_eq_getElem _ _ hk_lt
    have htake : raw.take (k + 1) = raw.take k ++ [rwk] := List.take_succ_eq_append_getElem hk_lt
    dsimp only
    simp only [genericDedupStep, hget]
    split_ifs with hdup
    · refine ⟨fun e he => by rw [htake]; exact List.mem_append_left _ (hsub e he), hnd, fun r hr => ?_,
        by dsimp only [acc] at hlen; wr_omega⟩
      rw [htake] at hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hcov r h1
      · simp only [List.mem_singleton] at h2; subst h2
        obtain ⟨R', hR'_mem, hiso⟩ := List.any_eq_true.mp hdup
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hR'_mem
        exact ⟨e, he, hiso⟩
    · have hdupf : (acc.map Prod.fst).any (rowIsoCheck a rwk.1) = false := Bool.eq_false_iff.mpr hdup
      refine ⟨fun e he => ?_, fun i hi j hj hij => ?_, fun r hr => ?_, by simp; dsimp only [acc] at hlen; wr_omega⟩
      · rw [htake]
        rcases List.mem_append.mp he with h1 | h2
        · exact List.mem_append_left _ (hsub e h1)
        · exact List.mem_append_right _ h2
      · by_cases hj_acc : j < acc.length
        · have hi_acc : i < acc.length := by wr_omega
          rw [List.getElem_append_left hi_acc, List.getElem_append_left hj_acc]
          exact hnd i hi_acc j hj_acc hij
        · have hj_eq : j = acc.length := by dsimp only [acc] at hj hj_acc ⊢; simp at hj; wr_omega
          have hi_acc : i < acc.length := by wr_omega
          subst hj_eq
          rw [List.getElem_append_left hi_acc, List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          have hmem_ai : (acc[i]'hi_acc).1 ∈ acc.map Prod.fst := List.mem_map_of_mem (List.getElem_mem hi_acc)
          have hf1 : rowIsoCheck a rwk.1 (acc[i]'hi_acc).1 = false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp hdupf _ hmem_ai)
          have hv1 : (acc[i]'hi_acc).1.IsValid a := hval _ (List.mem_of_mem_take (hsub _ (List.getElem_mem hi_acc)))
          have hv2 : rwk.1.IsValid a := hval _ (List.getElem_mem hk_lt)
          rw [rowIsoCheck_symm_valid hv1 hv2, hf1]
      · rw [htake] at hr
        rcases List.mem_append.mp hr with h1 | h2
        · obtain ⟨e, he, hiso⟩ := hcov r h1
          exact ⟨e, List.mem_append_left _ he, hiso⟩
        · simp only [List.mem_singleton] at h2; subst h2
          exact ⟨rwk, List.mem_append_right _ (List.mem_singleton_self _),
            rowIsoCheck_refl_valid (hval _ (List.getElem_mem hk_lt))⟩

private lemma encList_append_inj_gt {a b r₁ r₂ : List ℕ}
    (h : encList a ++ r₁ = encList b ++ r₂) : a = b ∧ r₁ = r₂ := by
  simp only [encList, List.cons_append] at h
  obtain ⟨hlen, hrest⟩ := List.cons.inj h
  exact List.append_inj hrest hlen

lemma rowWitness_encode_append_inj {W₁ W₂ : RowWitness} {r₁ r₂ : List ℕ}
    (h : W₁.encode ++ r₁ = W₂.encode ++ r₂) : W₁.encode = W₂.encode ∧ r₁ = r₂ := by
  have h1 : encLists W₁.branches ++ (encLists W₁.branchTrees ++ (encList W₁.joinEdges ++ r₁)) =
      encLists W₂.branches ++ (encLists W₂.branchTrees ++ (encList W₂.joinEdges ++ r₂)) := by
    simpa [RowWitness.encode, List.append_assoc] using h
  obtain ⟨hbr, h2⟩ := encLists_append_inj h1
  obtain ⟨htr, h3⟩ := encLists_append_inj h2
  obtain ⟨hjn, hr⟩ := encList_append_inj_gt h3
  exact ⟨by simp [RowWitness.encode, hbr, htr, hjn], hr⟩

theorem witnessChunks_unique :
    ∀ {ws₁ ws₂ : List RowWitness},
      (hlen : ws₁.length = ws₂.length) →
      (ws₁.map RowWitness.encode).flatten = (ws₂.map RowWitness.encode).flatten →
      ∀ i (hi : i < ws₁.length), (ws₁[i]'hi).encode = (ws₂[i]'(by wr_omega)).encode := by
  intro ws₁
  induction ws₁ with
  | nil => intro ws₂ _ _ i hi; simp at hi
  | cons w1 t1 ih =>
    intro ws₂ hlen hflat i hi
    cases ws₂ with
    | nil => simp at hlen
    | cons w2 t2 =>
      simp only [List.map_cons, List.flatten_cons] at hflat
      obtain ⟨hw, hrest⟩ := rowWitness_encode_append_inj hflat
      cases i with
      | zero => exact hw
      | succ k => exact ih (by simpa using hlen) hrest k (by simpa using hi)

theorem encLists_lbls_len_le {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a) :
    (encLists R.labels).length ≤ 1 + R.graph.n + a := by
  have hsum_le : (R.labels.map List.length).sum ≤ a := by
    have hdisj_sum : ∀ k ≤ R.graph.n,
        ((List.range k).map fun u => (R.labels.getD u []).length).sum =
        ((Finset.range k).biUnion fun u => (R.labels.getD u []).toFinset).card := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
          List.toFinset_card_of_nodup (hR.2.2.1 k (by wr_omega)).1]
        · wr_omega
        · rw [Finset.disjoint_biUnion_right]
          intro u hu; exact hR.2.2.2 k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
            (by have := Finset.mem_range.mp hu; wr_omega)
    have hsub : ((Finset.range R.graph.n).biUnion fun u => (R.labels.getD u []).toFinset) ⊆ Finset.range a := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_range.mpr ((hR.2.2.1 u (Finset.mem_range.mp hu)).2 x (List.mem_toFinset.mp hxu))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hmap : R.labels.map List.length = (List.range R.graph.n).map fun u => (R.labels.getD u []).length := by
      apply List.ext_getElem (by simp [hR.2.1])
      intro u hu _
      have hu' : u < R.labels.length := by simpa using hu
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hu']
    rw [hmap, hdisj_sum R.graph.n le_rfl]; exact hcard
  have hfm : (R.labels.flatMap encList).length = R.labels.length + (R.labels.map List.length).sum := by
    induction R.labels with
    | nil => simp
    | cons l ls ih => simp [encList, ih]; wr_omega
  unfold encLists
  rw [List.length_cons, hfm, hR.2.1]; wr_omega

theorem genericDedupStep_encode_le {a K : ℕ} {raw : List (ConcreteRow × RowWitness)}
    (hrow : ∀ p ∈ raw, p.1.encode.length ≤ 2 + 2 * K * K + 1 + 2 * K + a)
    {k : ℕ} (hk : k ≤ raw.length) :
    (encodeFolioTable (genericDedupStep a raw k)).length ≤
      1 + k * (2 + 2 * K * K + 1 + 2 * K + a) + ((raw.take k).flatMap fun p => p.2.encode).length := by
  induction k with
  | zero => simp [genericDedupStep, encodeFolioTable]
  | succ k ih =>
    have hk_lt : k < raw.length := by wr_omega
    have hih := ih (by wr_omega)
    wr_set acc := genericDedupStep a raw k
    wr_set rwk := raw[k]'hk_lt
    have hget : raw.getD k (emptyConcreteRow, emptyRowWitness) = rwk := List.getD_eq_getElem _ _ hk_lt
    have htake : ((raw.take (k + 1)).flatMap fun p => p.2.encode).length =
        ((raw.take k).flatMap fun p => p.2.encode).length + rwk.2.encode.length := by
      rw [List.take_succ_eq_append_getElem hk_lt, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hrk_le := hrow rwk (List.getElem_mem hk_lt)
    simp only [genericDedupStep, hget]
    split_ifs
    · have : (k + 1) * (2 + 2 * K * K + 1 + 2 * K + a) =
          k * (2 + 2 * K * K + 1 + 2 * K + a) + (2 + 2 * K * K + 1 + 2 * K + a) := Nat.succ_mul _ _
      dsimp only [acc, rwk] at hih hrk_le htake ⊢; wr_omega
    · have henc_app : (encodeFolioTable (acc ++ [rwk])).length =
          (encodeFolioTable acc).length + rwk.1.encode.length + rwk.2.encode.length := by
        simp [encodeFolioTable, List.flatMap_append]; wr_omega
      have : (k + 1) * (2 + 2 * K * K + 1 + 2 * K + a) =
          k * (2 + 2 * K * K + 1 + 2 * K + a) + (2 + 2 * K * K + 1 + 2 * K + a) := Nat.succ_mul _ _
      dsimp only [acc, rwk] at hih hrk_le htake henc_app ⊢; wr_omega

def genericToTablePerChunk (a d : ℕ) : ℕ :=
  let K := a + d
  let numC := (allCanonicalRowSpecs a d).length
  let perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  let rowCap := 2 + 2 * K * K + 1 + 2 * K + a
  numC * perSrc + 3 * rmSkipEncListsCost K + 115 * (K * K) + 40 * rowCap + 600

theorem scanRowInSrcCost_le_gt {a d : ℕ} {R : ConcreteRow}
    {entries : List (ConcreteRow × RowWitness)}
    (hRN : R.graph.n ≤ a + d) (hRM : R.graph.m ≤ (a + d) * (a + d))
    (hentN : ∀ e ∈ entries, e.1.graph.n ≤ a + d)
    (hentM : ∀ e ∈ entries, e.1.graph.m ≤ (a + d) * (a + d))
    (hcnt : entries.length ≤ (allCanonicalRowSpecs a d).length) :
    scanRowInSrcCost a R (.inr entries) ≤
      (allCanonicalRowSpecs a d).length *
        ((20 * ((a + d) * (a + d)) + 80 * ((a + d) * (a + d)) + 100) * 2 +
         (20 * a + 50 * ((a + d) + a + 2) + 60 * (a + d) + 100) * 2 +
         20 * (a + d) + (a + d) ^ (a + d) * (isRowIsoPermCost a (a + d) + gfOdomNextCost (a + d) + 50) +
         3 * rmSkipEncListsCost (a + d) + 500) + 120 := by
  wr_set K := a + d
  have hfold_le : ∀ (f : ConcreteRow → ℕ) (xs : List ConcreteRow) (init B : ℕ),
      init ≤ B → (∀ x ∈ xs, f x ≤ B) → xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
    intro f xs; induction xs with
    | nil => intro init B h _; exact h
    | cons x t ih =>
      intro init B hinit hall
      exact ih (max init (f x)) B (max_le hinit (hall x (List.mem_cons_self ..)))
        (fun y hy => hall y (List.mem_cons_of_mem x hy))
  unfold scanRowInSrcCost scanRowInSrcPerSrc
  dsimp only [rowSrcRows]
  wr_set mN := (entries.map Prod.fst).foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n
  wr_set mM := (entries.map Prod.fst).foldl (fun acc Rj => max acc Rj.graph.m) R.graph.m
  have hmN : mN ≤ K := by
    change (entries.map Prod.fst).foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n ≤ K
    exact hfold_le (fun Rj => Rj.graph.n) (entries.map Prod.fst) R.graph.n K hRN
      (fun r hr => by obtain ⟨e, he, rfl⟩ := (List.mem_map (l := entries) (f := Prod.fst)).mp hr; exact hentN e he)
  have hmM : mM ≤ K * K := by
    change (entries.map Prod.fst).foldl (fun acc Rj => max acc Rj.graph.m) R.graph.m ≤ K * K
    exact hfold_le (fun Rj => Rj.graph.m) (entries.map Prod.fst) R.graph.m (K * K) hRM
      (fun r hr => by obtain ⟨e, he, rfl⟩ := (List.mem_map (l := entries) (f := Prod.fst)).mp hr; exact hentM e he)
  have hsq : mN * mN ≤ K * K := Nat.mul_le_mul hmN hmN
  have hpow : R.graph.n ^ R.graph.n ≤ K ^ K := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · have : R.graph.n = 0 := by wr_omega
      rw [this, hK0]
    · exact le_trans (Nat.pow_le_pow_left hRN _) (Nat.pow_le_pow_right hKpos hRN)
  have hisop : isRowIsoPermCost a R.graph.n ≤ isRowIsoPermCost a K := by
    unfold isRowIsoPermCost; have := Nat.mul_le_mul hRN hRN; wr_omega
  have hodp : gfOdomNextCost R.graph.n ≤ gfOdomNextCost K := by unfold gfOdomNextCost; wr_omega
  have hmul_p : R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) ≤
      K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) := Nat.mul_le_mul hpow (by wr_omega)
  have hsk : rmSkipEncListsCost mN ≤ rmSkipEncListsCost K := by unfold rmSkipEncListsCost; wr_omega
  have hper_le :
      (20 * (mN * mN) + 80 * mM + 100) * 2 +
      (20 * a + 50 * (mN + a + 2) + 60 * mN + 100) * 2 +
      20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) +
      3 * rmSkipEncListsCost mN + 500 ≤
      (20 * (K * K) + 80 * (K * K) + 100) * 2 +
      (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
      20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
      3 * rmSkipEncListsCost K + 500 := by
    generalize mN * mN = s1 at hsq ⊢
    generalize K * K = s2 at hsq hmM ⊢
    generalize R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) = p1 at hmul_p ⊢
    generalize K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) = p2 at hmul_p ⊢
    generalize rmSkipEncListsCost mN = k1 at hsk ⊢
    generalize rmSkipEncListsCost K = k2 at hsk ⊢
    wr_omega
  have hmul := Nat.mul_le_mul (by simp; exact hcnt : (entries.map Prod.fst).length ≤ (allCanonicalRowSpecs a d).length) hper_le
  exact Nat.add_le_add_right hmul 120

end MinorDecomp
