module

public import MinorDecomp.Folio.RootedMinorRecFullMath
public import MinorDecomp.Folio.TableQueryAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Strictly Linear-Time Request (ii) Query for Lemma 14.1 (`RootedMinorQueryAlgo`)

Implements and verifies **request (ii)** of **Lemma 14.1 (`RootedMinor`)** (`rootedQuerySpec`):
given `(d, G, X, allowed)`, first computes a full folio table `entries` for `(G, X, d)` via
`rmRecFullProg`, then scans `allowed` in strictly linear time `O_{a,d}(G.size + |encodeConcreteRows allowed| + 1)`
(even when `allowed` contains duplicates or has length `Θ(N)`):

1. `rmQueryCheckOneRowProg` / `rmQueryCheckOneRow_meets`: scans `entries` for a row isomorphic to
   a single query row `R`. On **miss**, costs `O_{a,d}(1)` (independent of `G.size`!) and refunds
   the witness-pullback credit budget untouched; on **hit**, copies `R.encode` and invokes
   `tableLookupHitProg` ONCE (`O_{a,d}(G.size + 1)`), returning `outPtr + R.encode.length + W₁.encode.length > outPtr`.
2. `rmQueryScanProg` / `rmQueryScan_meets`: scans `encodeConcreteRows allowed` calling
   `rmQueryCheckOneRowProg`; stops immediately on the first hit (`outPtr < endOut`), paying the
   `O_{a,d}(G.size + 1)` hit cost AT MOST ONCE across the entire loop!
3. `rmQueryProg` / `rmQuery_meets`: calls `recFullP`, allocates `outCap + scrSz`, calls
   `rmQueryScanProg`, writes `(outPtr, outLen)` at `(hp, hp + 1)`, and proves `RootedQueryResult`.
4. `rmQueryMod` / `rmQueryMod_noRand`: deterministic linkable `Module String`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helpers & computable linear constants -/

private lemma free_split_rq (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_two_rq (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate_succ]

private lemma pt_le_block_rq (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private lemma block_merge_rq {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

/-- Per-entry miss step bound in `rmQueryCheckOneRowProg`, depending ONLY on `(a, d)`
(completely independent of `G.size`!). -/
def rmQueryMissPerEntry (a d : ℕ) : ℕ :=
  let K := a + d
  (20 * (K * K) + 80 * (K * K) + 100) * 2 +
  (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
  20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
  3 * rmSkipEncListsCost K + 400

/-- Full miss cost of checking ONE row `R ∈ allowed` against a folio table of `(G, X, d)`
(completely independent of `G.size`!). -/
def rmQueryOneRowMissCost (a d : ℕ) : ℕ :=
  let K := a + d
  3 * rmSkipEncListsCost K + gfNumRowsBound a d * rmQueryMissPerEntry a d + 300

/-- One-time hit cost (paid AT MOST ONCE across the whole `allowed` scan) for copying `R` and
pulling back a witness of encoded length at most `tblLen`. -/
def rmQueryHitCost (a d tblLen : ℕ) : ℕ :=
  let K := a + d
  20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
  50 * tblLen + 120 * K + (K * K) * (80 * (K * K) + 90) + 1800

/-- Unified linear constant `C_q(a, d)` so request (ii) query work + space beyond `recFull` is
bounded by `rmQueryLinConst a d * (G.size + (encodeConcreteRows allowed).length + 1)`. -/
def rmQueryLinConst (a d : ℕ) : ℕ :=
  let K := a + d
  rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K +
  20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
  60 * folioTableEncConst a d + 120 * K + (K * K) * (80 * (K * K) + 90) +
  tableLookupScratch a K + 4200

theorem computable_rmQueryLinConst : Computable (fun p : ℕ × ℕ => rmQueryLinConst p.1 p.2) := by
  have cadd : ∀ {g₁ g₂ : ℕ × ℕ → ℕ}, Computable g₁ → Computable g₂ → Computable (fun p => g₁ p + g₂ p) :=
    fun h1 h2 => Primrec.nat_add.to_comp.comp h1 h2
  have cmul : ∀ {g₁ g₂ : ℕ × ℕ → ℕ}, Computable g₁ → Computable g₂ → Computable (fun p => g₁ p * g₂ p) :=
    fun h1 h2 => Primrec.nat_mul.to_comp.comp h1 h2
  have cK : Computable (fun p : ℕ × ℕ => p.1 + p.2) := cadd Computable.fst Computable.snd
  have cK2 : Computable (fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2)) := cmul cK cK
  have cKK : Computable (fun p : ℕ × ℕ => (p.1 + p.2) ^ (p.1 + p.2)) :=
    primrec_nat_pow.to_comp.comp cK cK
  have cskip : Computable (fun p : ℕ × ℕ => rmSkipEncListsCost (p.1 + p.2)) := by
    unfold rmSkipEncListsCost; exact cadd (cmul (Computable.const 35) cK) (Computable.const 60)
  have cidx : Computable (fun p : ℕ × ℕ => indexEncListsCost (p.1 + p.2)) := by
    unfold indexEncListsCost; exact cadd (cmul (Computable.const 40) cK) (Computable.const 60)
  have cisoP : Computable (fun p : ℕ × ℕ => isRowIsoPermCost p.1 (p.1 + p.2)) := by
    unfold isRowIsoPermCost
    exact cadd (cadd (cadd (cmul (Computable.const 160) cK2) (cmul (Computable.const 80) cK))
      (cmul (Computable.const 60) Computable.fst)) (Computable.const 150)
  have codom : Computable (fun p : ℕ × ℕ => gfOdomNextCost (p.1 + p.2)) := by
    unfold gfOdomNextCost; exact cadd (cmul (Computable.const 70) cK) (Computable.const 70)
  have cnumR : Computable (fun p : ℕ × ℕ => gfNumRowsBound p.1 p.2) :=
    primrec_gfNumRowsBound.to_comp
  have cmrb : Computable (fun p : ℕ × ℕ => maxRowBufLen p.1 p.2) := by
    refine (cadd (cadd (cadd (cadd (Computable.const 2) (cmul (Computable.const 2) cK2))
      (Computable.const 1)) (cmul (Computable.const 2) cK)) Computable.fst).of_eq fun p => ?_
    unfold maxRowBufLen; ring
  have cscr : Computable (fun p : ℕ × ℕ => tableLookupScratch p.1 (p.1 + p.2)) := by
    refine (cadd (cadd (cmul (Computable.const 2) cK2) (cmul (Computable.const 2) Computable.fst))
      (cmul (Computable.const 3) cK)).of_eq fun p => ?_
    unfold tableLookupScratch rowIsoScratch; ring
  have cmissPer : Computable (fun p : ℕ × ℕ => rmQueryMissPerEntry p.1 p.2) := by
    unfold rmQueryMissPerEntry
    exact cadd (cadd (cadd (cadd (cadd
      (cmul (cadd (cadd (cmul (Computable.const 20) cK2) (cmul (Computable.const 80) cK2)) (Computable.const 100)) (Computable.const 2))
      (cmul (cadd (cadd (cadd (cmul (Computable.const 20) Computable.fst)
        (cmul (Computable.const 50) (cadd (cadd cK Computable.fst) (Computable.const 2))))
        (cmul (Computable.const 60) cK)) (Computable.const 100)) (Computable.const 2)))
      (cmul (Computable.const 20) cK))
      (cmul cKK (cadd (cadd cisoP codom) (Computable.const 50))))
      (cmul (Computable.const 3) cskip)) (Computable.const 400)
  have cmiss : Computable (fun p : ℕ × ℕ => rmQueryOneRowMissCost p.1 p.2) := by
    unfold rmQueryOneRowMissCost
    exact cadd (cadd (cmul (Computable.const 3) cskip) (cmul cnumR cmissPer)) (Computable.const 300)
  have cft : Computable (fun p : ℕ × ℕ => folioTableEncConst p.1 p.2) :=
    computable_folioTableEncConst
  unfold rmQueryLinConst
  exact cadd (cadd (cadd (cadd (cadd (cadd (cadd (cadd (cadd
    cmiss (cmul (Computable.const 3) cskip))
    (cmul (Computable.const 20) cmrb))
    (cmul (Computable.const 4) cskip))
    (cmul (Computable.const 2) cidx))
    (cmul (Computable.const 60) cft))
    (cmul (Computable.const 120) cK))
    (cmul cK2 (cadd (cmul (Computable.const 80) cK2) (Computable.const 90))))
    cscr) (Computable.const 4200)

private lemma encLists_labels_len_le {a d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid a) (hdet : R.detail ≤ d) :
    (encLists R.labels).length ≤ 1 + (a + d) + a := by
  have hn := concreteRow_n_le hR hdet
  have h1 : (encLists R.labels).length = 1 + R.labels.length + (R.labels.map List.length).sum := by
    unfold encLists
    have haux : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := fun ls => by
      induction ls with | nil => simp | cons l t ih => simp [encList, ih]; wr_omega
    rw [List.length_cons, haux]; wr_omega
  have hsum : (R.labels.map List.length).sum ≤ a := by
    have hdisj : ∀ k ≤ R.labels.length,
        ((List.range k).map fun u => (R.labels.getD u []).length).sum =
        ((Finset.range k).biUnion fun u => (R.labels.getD u []).toFinset).card := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < R.labels.length := by wr_omega
        have hk_n : k < R.graph.n := hR.2.1 ▸ hk_lt
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
          List.toFinset_card_of_nodup]
        · wr_omega
        · exact (hR.2.2.1 k hk_n).1
        · rw [Finset.disjoint_biUnion_right]
          intro u hu
          have hu_lt : u < k := Finset.mem_range.mp hu
          have hu_n : u < R.graph.n := by wr_omega
          exact hR.2.2.2 k hk_n u hu_n (by wr_omega)
    have hsub : ((Finset.range R.labels.length).biUnion fun u => (R.labels.getD u []).toFinset) ⊆
        Finset.range a := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      have hu_lt : u < R.labels.length := Finset.mem_range.mp hu
      exact Finset.mem_range.mpr ((hR.2.2.1 u (hR.2.1 ▸ hu_lt)).2 x (List.mem_toFinset.mp hxu))
    have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
    have hmap : R.labels.map List.length =
        (List.range R.labels.length).map fun u => (R.labels.getD u []).length := by
      apply List.ext_getElem (by simp)
      intro u hu _
      have hu' : u < R.labels.length := by simpa using hu
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hu']
    rw [hmap, hdisj R.labels.length le_rfl]; exact hcard
  have hrl := hR.2.1; wr_omega

private lemma concreteRow_encode_len_le_max {a d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid a) (hdet : R.detail ≤ d) :
    R.encode.length ≤ maxRowBufLen a d := by
  have hn := concreteRow_n_le hR hdet
  have hm := concreteRow_m_le hR hdet
  have hlbl := encLists_labels_len_le hR hdet
  have hlen : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
    rw [ConcreteRow.encode, List.length_append]
    simp [Graph.encode, encPairs, Graph.m]; wr_omega
  unfold maxRowBufLen; dsimp only; wr_omega

private lemma rowIsoCheckCost_le_missPer {a d : ℕ} {R₁ R₂ : ConcreteRow}
    (hR1 : R₁.IsValid a) (hdet1 : R₁.detail ≤ d) (hR2 : R₂.IsValid a) (hdet2 : R₂.detail ≤ d) :
    rowIsoCheckCost a R₁ R₂ + skipSrcEntryCost (.inr (R₂, emptyRowWitness)) + 80 ≤
      rmQueryMissPerEntry a d := by
  wr_set K := a + d
  have hn1 : R₁.graph.n ≤ K := concreteRow_n_le hR1 hdet1
  have hm1 : R₁.graph.m ≤ K * K := concreteRow_m_le hR1 hdet1
  have hn2 : R₂.graph.n ≤ K := concreteRow_n_le hR2 hdet2
  have hm2 : R₂.graph.m ≤ K * K := concreteRow_m_le hR2 hdet2
  have hlbl1 := encLists_labels_len_le hR1 hdet1
  have hlbl2 := encLists_labels_len_le hR2 hdet2
  have h1 : R₁.graph.n * R₁.graph.n ≤ K * K := Nat.mul_le_mul hn1 hn1
  have h2 : R₂.graph.n * R₂.graph.n ≤ K * K := Nat.mul_le_mul hn2 hn2
  have h3 : R₁.graph.n ^ R₁.graph.n ≤ K ^ K := by
    have ha : R₁.graph.n ^ R₁.graph.n ≤ K ^ R₁.graph.n := Nat.pow_le_pow_left hn1 _
    by_cases hK0 : K = 0
    · have : R₁.graph.n = 0 := by wr_omega
      simp [this, hK0]
    · exact le_trans ha (Nat.pow_le_pow_right (by wr_omega) hn1)
  have h4 : isRowIsoPermCost a R₁.graph.n ≤ isRowIsoPermCost a K := by
    unfold isRowIsoPermCost; wr_omega
  have h5 : gfOdomNextCost R₁.graph.n ≤ gfOdomNextCost K := by
    unfold gfOdomNextCost; wr_omega
  have h6 := Nat.mul_le_mul h3 (show isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 50 ≤
    isRowIsoPermCost a K + gfOdomNextCost K + 50 by wr_omega)
  have h7 : rmSkipEncListsCost R₂.graph.n ≤ rmSkipEncListsCost K := by
    unfold rmSkipEncListsCost; wr_omega
  have h8 : skipSrcEntryCost (.inr (R₂, emptyRowWitness)) = 3 * rmSkipEncListsCost R₂.graph.n + 100 := rfl
  have hfl1 : fillLabelOfNameCost a R₁ ≤ 20 * a + 50 * (K + a + 2) + 60 * K + 100 := by
    unfold fillLabelOfNameCost; dsimp only [K] at hlbl1 hn1 ⊢; wr_omega
  have hfl2 : fillLabelOfNameCost a R₂ ≤ 20 * a + 50 * (K + a + 2) + 60 * K + 100 := by
    unfold fillLabelOfNameCost; dsimp only [K] at hlbl2 hn2 ⊢; wr_omega
  have ha1 : fillAdjMatCost R₁.graph ≤ 20 * (K * K) + 80 * (K * K) + 100 := by
    unfold fillAdjMatCost; dsimp only [K] at h1 hm1 ⊢; wr_omega
  have ha2 : fillAdjMatCost R₂.graph ≤ 20 * (K * K) + 80 * (K * K) + 100 := by
    unfold fillAdjMatCost; dsimp only [K] at h2 hm2 ⊢; wr_omega
  unfold rowIsoCheckCost rmQueryMissPerEntry
  dsimp only [K] at h1 h2 h6 h7 hfl1 hfl2 ha1 ha2 ⊢
  wr_omega

private lemma tableLookupHitCost_le_hit {a d tblLen : ℕ} {R R2 : ConcreteRow} {perm : List ℕ} {W2 : RowWitness}
    (hR_val : R.IsValid a) (hR2_val : R2.IsValid a)
    (hR_len : R.encode.length ≤ maxRowBufLen a d)
    (hiso : isRowIsoPerm a R R2 perm = true)
    (hbr : W2.branches.length = R2.graph.n) (htr : W2.branchTrees.length = R2.graph.n)
    (hjn : W2.joinEdges.length = R2.graph.m)
    (hn1 : R.graph.n ≤ a + d) (hm1 : R.graph.m ≤ (a + d) * (a + d))
    (hn2 : R2.graph.n ≤ a + d) (hm2 : R2.graph.m ≤ (a + d) * (a + d))
    (hwLen : W2.encode.length ≤ tblLen) :
    18 * R.encode.length + 12 + tableLookupHitCost R R2 perm W2 + 3 * rmSkipEncListsCost (a + d) + 200 ≤
      rmQueryHitCost a d tblLen := by
  wr_set K := a + d
  have hperm_len : perm.length = R.graph.n := by
    unfold isRowIsoPerm isPermOf at hiso
    simp only [Bool.and_eq_true, beq_iff_eq] at hiso
    exact hiso.1.2.1
  have hsk : rmSkipEncListsCost R2.labels.length ≤ rmSkipEncListsCost K := by
    rw [hR2_val.2.1]; unfold rmSkipEncListsCost; wr_omega
  have hidx : indexEncListsCost R.graph.n ≤ indexEncListsCost K := by
    unfold indexEncListsCost; wr_omega
  have hmul : R.graph.m * (80 * R2.graph.m + 90) ≤ (K * K) * (80 * (K * K) + 90) :=
    Nat.mul_le_mul hm1 (by wr_omega)
  have hpb_eq := pullback_encode_length_eq hR_val hR2_val hiso hbr htr hjn (rowIsoPerm_edges_match hR_val hR2_val hiso).1
  have hemit_sum : emitPermEncListsCost W2.branches perm + emitPermEncListsCost W2.branchTrees perm ≤
      25 * (W2.pullback R R2 perm).encode.length + 120 * K + 200 := by
    dsimp only [emitPermEncListsCost]
    have hlen_pb : (W2.pullback R R2 perm).encode.length =
        (encLists ((List.range perm.length).map fun u => W2.branches.getD (perm.getD u 0) [])).length +
        (encLists ((List.range perm.length).map fun u => W2.branchTrees.getD (perm.getD u 0) [])).length +
        (encList (W2.pullback R R2 perm).joinEdges).length := by
      rw [RowWitness.encode, List.length_append, List.length_append]
      simp [RowWitness.pullback, hperm_len]
    wr_omega
  have hpw : pullbackWitnessCost R R2 perm W2 ≤
      2 * indexEncListsCost K + 50 * tblLen + 120 * K + (K * K) * (80 * (K * K) + 90) + 1200 := by
    have h25 : 25 * (W2.pullback R R2 perm).encode.length ≤ 50 * tblLen := by wr_omega
    unfold pullbackWitnessCost; wr_omega
  unfold tableLookupHitCost rmQueryHitCost
  dsimp only [K] at hsk hidx hpw ⊢; wr_omega

private lemma concreteRows_split (rows : List ConcreteRow) {idx : ℕ} (hidx : idx < rows.length) :
    encodeConcreteRows rows =
      (rows.length :: (rows.take idx).flatMap ConcreteRow.encode) ++
      (rows[idx]'hidx).encode ++
      (rows.drop (idx + 1)).flatMap ConcreteRow.encode := by
  unfold encodeConcreteRows
  have h1 : rows = rows.take idx ++ [rows[idx]'hidx] ++ rows.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  conv_lhs => rw [h1, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp [List.cons_append, List.append_assoc]

private lemma encodeConcreteRows_length_ge (rows : List ConcreteRow) :
    rows.length < (encodeConcreteRows rows).length := by
  unfold encodeConcreteRows
  have haux : ∀ rs : List ConcreteRow, rs.length ≤ (rs.flatMap ConcreteRow.encode).length := fun rs => by
    induction rs with
    | nil => simp
    | cons r t ih =>
      have hp := r.encode_length_pos
      rw [List.flatMap_cons, List.length_append, List.length_cons]; wr_omega
  have := haux rows; rw [List.length_cons]; wr_omega

private lemma folioTable_split_rq (entries : List (ConcreteRow × RowWitness)) {idx : ℕ}
    (hidx : idx < entries.length) :
    encodeFolioTable entries =
      (entries.length :: (entries.take idx).flatMap fun p => p.1.encode ++ p.2.encode) ++
      ((entries[idx]'hidx).1.encode ++ (entries[idx]'hidx).2.encode) ++
      (entries.drop (idx + 1)).flatMap fun p => p.1.encode ++ p.2.encode := by
  unfold encodeFolioTable
  have h1 : entries = entries.take idx ++ [entries[idx]'hidx] ++ entries.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  conv_lhs => rw [h1, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp [List.cons_append, List.append_assoc]

/-! ## Section 2: Checking one allowed row (`rmQueryCheckOneRowProg`) -/

/-- Hit-branch helper for `rmQueryCheckOneRowProg`: measures `R.encode.length`, copies `R.encode`
to `outPtr`, and pulls back the matching witness to `outPtr + R.encode.length`. -/
wram_def rmQueryEmitHitProg (skipEntryP copyP hitP : ℕ) (rPos, pos, permBuf, outPtr, pullScr) {
  rEnd := skipEntryP(0, rPos)
  rLen := rEnd - rPos
  x := copyP(rPos, outPtr, rLen)
  endOut := hitP(rPos, pos, permBuf, outPtr + rLen, pullScr)
  return endOut
}

/-- Inner scan loop of `rmQueryCheckOneRowProg` with precomputed scratch pointers `permBuf` and
`pullScr`. -/
wram_def rmQueryCheckOneRowLoopProg (isoP skipEntryP emitHitP : ℕ)
    (a, rPos, tblPtr, outPtr, scratch, permBuf, pullScr) {
  cnt := mem[tblPtr]
  pos := tblPtr + 1
  idx := 0
  while idx < cnt {
    ok := isoP(a, rPos, pos, scratch, permBuf)
    if ok == 1 {
      endOut := emitHitP(rPos, pos, permBuf, outPtr, pullScr)
      return endOut
    } else {
      pos := skipEntryP(1, pos)
      idx := idx + 1
    }
  }
  return outPtr
}

/-- Checks a single query row `R` (at `rPos`, on `a` names) against `encodeFolioTable entries` (at
`tblPtr`). On hit, writes `R.encode ++ W₁.encode` at `outPtr` and returns `outPtr + (R.encode ++ W₁.encode).length > outPtr`;
on miss, returns `outPtr` AND refunds the one-time hit budget! -/
wram_def rmQueryCheckOneRowProg (loopP : ℕ) (a, rPos, tblPtr, outPtr, scratch) {
  rN := mem[rPos]
  permBuf := scratch + rN * rN + rN * rN
  permBuf := permBuf + a + a
  pullScr := permBuf + rN
  res := loopP(a, rPos, tblPtr, outPtr, scratch, permBuf, pullScr)
  return res
}

structure RmQueryCheckArgs where
  a : ℕ
  d : ℕ
  R : ConcreteRow
  entries : List (ConcreteRow × RowWitness)
  outCap : ℕ
  hitBud : ℕ

def rmQueryCheckOneRowSpec (w : ℕ) : Spec RmQueryCheckArgs where
  pre := fun x args => ⨆ (rPos : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let a := x.a; let d := x.d; let R := x.R; let entries := x.entries
    ⌜args = [a, rPos, tblPtr, outPtr, scratch] ∧
      R.IsValid a ∧ R.detail ≤ d ∧
      entries.length ≤ gfNumRowsBound a d ∧
      (∀ e ∈ entries, e.1.IsValid a ∧ e.1.detail ≤ d ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧
        R.encode.length + e.2.encode.length ≤ x.outCap ∧
        e.2.encode.length ≤ (encodeFolioTable entries).length) ∧
      rmQueryHitCost a d (encodeFolioTable entries).length ≤ x.hitBud ∧
      rPos + R.encode.length < 2 ^ w ∧
      tblPtr + (encodeFolioTable entries).length < 2 ^ w ∧
      outPtr + x.outCap < 2 ^ w ∧
      scratch + tableLookupScratch a (a + d) < 2 ^ w ∧
      entries.length + 2 < 2 ^ w ∧
      (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
      a + 2 < 2 ^ w⌝ *
    Assn.list rPos R.encode *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.block outPtr x.outCap *
    Assn.block scratch (tableLookupScratch a (a + d)) *
    $ ((rmQueryOneRowMissCost a d + x.hitBud : ℕ) : ℤ)
  post := fun x args endOut => ⨆ (rPos : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ)
      (res : Option RowWitness),
    let words := match res with | some W => x.R.encode ++ W.encode | none => []
    ⌜args = [x.a, rPos, tblPtr, outPtr, scratch] ∧
      endOut = outPtr + words.length ∧
      (res.isSome ↔ outPtr < endOut) ∧
      TableLookupResult x.a x.R x.entries res⌝ *
    Assn.list rPos x.R.encode *
    Assn.list tblPtr (encodeFolioTable x.entries) *
    Assn.list outPtr words *
    Assn.block (outPtr + words.length) (x.outCap - words.length) *
    Assn.block scratch (tableLookupScratch x.a (x.a + x.d)) *
    $ ((match res with | some _ => 0 | none => x.hitBud : ℕ) : ℤ)

private lemma queryScratch_split (a rN K scratch : ℕ) (hrN : rN ≤ K) :
    Assn.block scratch (tableLookupScratch a K) =
      Assn.block scratch (rowIsoScratch a rN) *
      Assn.block (scratch + rowIsoScratch a rN) rN *
      Assn.block (scratch + rowIsoScratch a rN + rN) (rN + rN) *
      Assn.block (scratch + tableLookupScratch a rN) (tableLookupScratch a K - tableLookupScratch a rN) := by
  have hle : tableLookupScratch a rN ≤ tableLookupScratch a K := by
    unfold tableLookupScratch rowIsoScratch
    have : rN * rN ≤ K * K := Nat.mul_le_mul hrN hrN
    wr_omega
  symm
  rw [← Assn.block_add,
    show scratch + rowIsoScratch a rN + rN = scratch + (rowIsoScratch a rN + rN) by wr_omega,
    ← Assn.block_add,
    show rowIsoScratch a rN + rN + (rN + rN) = tableLookupScratch a rN by
      unfold tableLookupScratch; wr_omega,
    ← Assn.block_add]
  congr 1; wr_omega

private lemma copy_to_block_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hcopy : Meets w prog f ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)) :
    Meets w prog f ({
      pre := fun (src : List ℕ) args => ⨆ (s : ℕ) (d : ℕ),
        ⌜args = [s, d, src.length] ∧ s + src.length < 2 ^ w ∧ d + src.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list s src * Assn.block d src.length * $ ((18 * src.length + 12 : ℕ) : ℤ),
      post := fun (src : List ℕ) args _ => ⨆ (s : ℕ) (d : ℕ),
        ⌜args = [s, d, src.length]⌝ * Assn.list s src * Assn.list d src } : Spec (List ℕ)) := by
  obtain ⟨body, hbody, htri⟩ := hcopy
  refine ⟨body, hbody, fun src args => ?_⟩
  let P0 : ℕ → ℕ → List ℕ → Regs → Assn := fun s d dst ρ =>
    ⌜ρ = argRegs args⌝ *
    (⌜args = [s, d, src.length] ∧ s + src.length < 2 ^ w ∧ d + src.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list s src * (⌜dst.length = src.length⌝ * Assn.list d dst) * $ ((18 * src.length + 12 : ℕ) : ℤ))
  refine WordRAM.Tri.mono_pre (P := fun ρ => ⨆ s, ⨆ d, ⨆ dst, P0 s d dst ρ) ?_ (fun ρ => ?_)
  · refine WordRAM.Tri.exists_pre fun s => WordRAM.Tri.exists_pre fun d => WordRAM.Tri.exists_pre fun dst => ?_
    refine ((htri (src, dst) args).mono_pre fun ρ => ?_).mono_post fun o _ => ?_
    · dsimp only [P0, Spec.withCost, copySpec]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine le_trans ?_ (le_iSup _ s)
      refine le_trans ?_ (le_iSup _ d)
      sep_entail
    · dsimp only [copySpec]
      refine iSup_le fun s' => iSup_le fun d' => ?_
      refine le_trans ?_ (le_iSup _ s')
      refine le_trans ?_ (le_iSup _ d')
      sep_entail
  · dsimp only [P0, Assn.block]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun s => iSup_le fun d => iSup_le fun dst => ?_
    refine le_trans ?_ (le_iSup _ s)
    refine le_trans ?_ (le_iSup _ d)
    refine le_trans ?_ (le_iSup _ dst)
    exact le_rfl

structure RmQueryEmitHitArgs where
  a : ℕ
  R : ConcreteRow
  R2 : ConcreteRow
  perm : List ℕ
  W2 : RowWitness
  outCap : ℕ

def rmQueryEmitHitSpec (w : ℕ) : Spec RmQueryEmitHitArgs where
  pre := fun x args => ⨆ (rPos : ℕ) (pos : ℕ) (permBuf : ℕ) (outPtr : ℕ) (pullScr : ℕ),
    let rN := x.R.graph.n
    ⌜args = [rPos, pos, permBuf, outPtr, pullScr] ∧
      x.R.IsValid x.a ∧ x.R2.IsValid x.a ∧
      isRowIsoPerm x.a x.R x.R2 x.perm = true ∧
      x.W2.branches.length = x.R2.graph.n ∧ x.W2.branchTrees.length = x.R2.graph.n ∧
      x.W2.joinEdges.length = x.R2.graph.m ∧
      x.R.encode.length + x.W2.encode.length ≤ x.outCap ∧
      rPos + x.R.encode.length < 2 ^ w ∧
      pos + (x.R2.encode ++ x.W2.encode).length < 2 ^ w ∧
      permBuf + rN < 2 ^ w ∧
      outPtr + x.outCap < 2 ^ w ∧
      pullScr + (rN + rN) < 2 ^ w ∧
      rN + 2 < 2 ^ w ∧ x.R.graph.m + 2 < 2 ^ w ∧
      x.R2.graph.n + 2 < 2 ^ w ∧ x.R2.graph.m + 2 < 2 ^ w⌝ *
    Assn.list rPos x.R.encode *
    Assn.list pos (x.R2.encode ++ x.W2.encode) *
    Assn.list permBuf x.perm *
    Assn.block outPtr x.outCap *
    Assn.block pullScr (rN + rN) *
    $ ((skipSrcEntryCost (.inl x.R) + 18 * x.R.encode.length + 12 +
        tableLookupHitCost x.R x.R2 x.perm x.W2 + 60 : ℕ) : ℤ)
  post := fun x args endOut => ⨆ (rPos : ℕ) (pos : ℕ) (permBuf : ℕ) (outPtr : ℕ) (pullScr : ℕ),
    let rN := x.R.graph.n
    let W₁ := x.W2.pullback x.R x.R2 x.perm
    let words := x.R.encode ++ W₁.encode
    ⌜args = [rPos, pos, permBuf, outPtr, pullScr] ∧
      endOut = outPtr + words.length ∧
      words.length ≤ x.outCap⌝ *
    Assn.list rPos x.R.encode *
    Assn.list pos (x.R2.encode ++ x.W2.encode) *
    Assn.list permBuf x.perm *
    Assn.list outPtr words *
    Assn.block (outPtr + words.length) (x.outCap - words.length) *
    Assn.block pullScr (rN + rN)

theorem rmQueryEmitHit_meets {w : ℕ} {prog : Program} {f skipEntryP copyP hitP : ℕ}
    (hproc : prog.procs[f]? = some (rmQueryEmitHitProg skipEntryP copyP hitP))
    (hskipE : Meets w prog skipEntryP ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 18 * x.1.length + 12))
    (hhit : Meets w prog hitP ((tableLookupHitSpec w).withCost fun x _ =>
      tableLookupHitCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)) :
    Meets w prog f (rmQueryEmitHitSpec w) := by
  have hcopyB := copy_to_block_meets hcopy
  clear hcopy
  sep_enter x with hR hR2 hiso hbr htr hjn houtCap hrW hposW hpermW houtW hpullW hrNW hrMW hr2NW hr2MW
  rcases x with ⟨a, R, R2, perm, W2, outCap⟩
  dsimp only at hR hR2 hiso hbr htr hjn houtCap hrW hposW hpermW houtW hpullW hrNW hrMW hr2NW hr2MW ⊢
  have hRlbl : (srcEntryRow (.inl R)).labels.length = (srcEntryRow (.inl R)).graph.n := hR.2.1
  -- graph size bounds in srcEntryRow form
  have hRnW_s : (srcEntryRow (.inl R)).graph.n + 2 < 2 ^ w := hrNW
  have hRmW_s : (srcEntryRow (.inl R)).graph.m + 2 < 2 ^ w := hrMW
  have hrW_s : rPos + (srcEntryWords (.inl R)).length < 2 ^ w := hrW
  sep_step from (.inl R : ConcreteRow ⊕ (ConcreteRow × RowWitness)) -- rEnd := skipEntryP(0, rPos)
  sep_step -- rLen := rEnd - rPos
  have hrLen_eq : rPos + (srcEntryWords (.inl R)).length - rPos = R.encode.length := by
    simp [srcEntryWords]
  have hblk_sp : Assn.block outPtr outCap =
      Assn.block outPtr R.encode.length * Assn.block (outPtr + R.encode.length) (outCap - R.encode.length) := by
    rw [← Assn.block_add, Nat.add_sub_cancel' (by wr_omega)]
  have houtRW : outPtr + R.encode.length < 2 ^ w := by wr_omega
  have houtRestW : outPtr + R.encode.length + (outCap - R.encode.length) < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply hblk_sp
  sep_step from R.encode with _ -- x := copyP(rPos, outPtr, rLen)
  have hperm_len : perm.length = R.graph.n := by
    unfold isRowIsoPerm isPermOf at hiso
    simp only [Bool.and_eq_true, beq_iff_eq] at hiso
    exact hiso.1.2.1
  sep_step from (a, R, R2, perm, W2, outCap - R.encode.length) -- endOut := hitP(...)
  wr_set W₁ := W2.pullback R R2 perm
  have hW_len : W₁.encode.length ≤ outCap - R.encode.length := by
    have := ‹W₁.encode.length ≤ outCap - R.encode.length›; exact this
  sep_apply (show Assn.list outPtr R.encode * Assn.list (outPtr + R.encode.length) W₁.encode =
      Assn.list outPtr (R.encode ++ W₁.encode) by rw [Assn.list_append])
  have hsub_eq : outCap - R.encode.length - W₁.encode.length = outCap - (R.encode ++ W₁.encode).length := by
    rw [List.length_append]; wr_omega
  have hadd_eq : outPtr + R.encode.length + W₁.encode.length = outPtr + (R.encode ++ W₁.encode).length := by
    rw [List.length_append]; wr_omega
  sep_apply (show Assn.block (outPtr + R.encode.length + W₁.encode.length) (outCap - R.encode.length - W₁.encode.length) =
      Assn.block (outPtr + (R.encode ++ W₁.encode).length) (outCap - (R.encode ++ W₁.encode).length) by
    rw [hadd_eq, hsub_eq])
  have hwLen_le : (R.encode ++ W₁.encode).length ≤ outCap := by rw [List.length_append]; wr_omega
  have hendOut_eq : endOut = outPtr + (R.encode ++ W₁.encode).length := by
    rw [hendOut, ‹rEnd - rPos = R.encode.length›, List.length_append, Nat.add_assoc]
  sep_step -- return endOut

def rmQueryCheckOneRowLoopSpec (w : ℕ) : Spec RmQueryCheckArgs where
  pre := fun x args => ⨆ (rPos : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let a := x.a; let d := x.d; let R := x.R; let entries := x.entries
    let rN := R.graph.n
    ⌜args = [a, rPos, tblPtr, outPtr, scratch,
        scratch + rowIsoScratch a rN, scratch + rowIsoScratch a rN + rN] ∧
      R.IsValid a ∧ R.detail ≤ d ∧
      entries.length ≤ gfNumRowsBound a d ∧
      (∀ e ∈ entries, e.1.IsValid a ∧ e.1.detail ≤ d ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧
        R.encode.length + e.2.encode.length ≤ x.outCap ∧
        e.2.encode.length ≤ (encodeFolioTable entries).length) ∧
      rmQueryHitCost a d (encodeFolioTable entries).length ≤ x.hitBud ∧
      rPos + R.encode.length < 2 ^ w ∧
      tblPtr + (encodeFolioTable entries).length < 2 ^ w ∧
      outPtr + x.outCap < 2 ^ w ∧
      scratch + tableLookupScratch a (a + d) < 2 ^ w ∧
      entries.length + 2 < 2 ^ w ∧
      (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
      a + 2 < 2 ^ w⌝ *
    Assn.list rPos R.encode *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.block outPtr x.outCap *
    Assn.block scratch (rowIsoScratch a rN) *
    Assn.block (scratch + rowIsoScratch a rN) rN *
    Assn.block (scratch + rowIsoScratch a rN + rN) (rN + rN) *
    $ ((entries.length * rmQueryMissPerEntry a d + x.hitBud + 100 : ℕ) : ℤ)
  post := fun x args endOut => ⨆ (rPos : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ)
      (res : Option RowWitness),
    let rN := x.R.graph.n
    let words := match res with | some W => x.R.encode ++ W.encode | none => []
    ⌜args = [x.a, rPos, tblPtr, outPtr, scratch,
        scratch + rowIsoScratch x.a rN, scratch + rowIsoScratch x.a rN + rN] ∧
      endOut = outPtr + words.length ∧
      (res.isSome ↔ outPtr < endOut) ∧
      TableLookupResult x.a x.R x.entries res⌝ *
    Assn.list rPos x.R.encode *
    Assn.list tblPtr (encodeFolioTable x.entries) *
    Assn.list outPtr words *
    Assn.block (outPtr + words.length) (x.outCap - words.length) *
    Assn.block scratch (rowIsoScratch x.a rN) *
    Assn.block (scratch + rowIsoScratch x.a rN) rN *
    Assn.block (scratch + rowIsoScratch x.a rN + rN) (rN + rN) *
    $ ((match res with | some _ => 0 | none => x.hitBud : ℕ) : ℤ)

theorem rmQueryCheckOneRowLoop_meets {w : ℕ} {prog : Program} {f isoP skipEntryP emitHitP : ℕ}
    (hproc : prog.procs[f]? = some (rmQueryCheckOneRowLoopProg isoP skipEntryP emitHitP))
    (hiso : Meets w prog isoP ((rowIsoCheckSpec w).withCost fun x _ => rowIsoCheckCost x.1 x.2.1 x.2.2))
    (hskipE : Meets w prog skipEntryP ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent))
    (hemitHit : Meets w prog emitHitP (rmQueryEmitHitSpec w)) :
    Meets w prog f (rmQueryCheckOneRowLoopSpec w) := by
  sep_enter x with hR hRdet hentLen hent hhitBud hrW htblW houtW hscrW hcntW h2adW haW
  rcases x with ⟨a, d, R, entries, outCap, hitBud⟩
  dsimp only at hR hRdet hentLen hent hhitBud hrW htblW houtW hscrW hcntW h2adW haW ⊢
  wr_set K := a + d
  wr_set rN := R.graph.n
  wr_set rM := R.graph.m
  have hrN_le : rN ≤ K := concreteRow_n_le hR hRdet
  have hrM_le : rM ≤ K * K := concreteRow_m_le hR hRdet
  have hrN_sq : rN * rN ≤ K * K := Nat.mul_le_mul hrN_le hrN_le
  have hR_len_le : R.encode.length ≤ maxRowBufLen a d := concreteRow_encode_len_le_max hR hRdet
  have hr_pos : 1 ≤ R.encode.length := R.encode_length_pos
  have htbl_pos : 1 ≤ (encodeFolioTable entries).length := by simp [encodeFolioTable]
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrNW : rN + 2 < 2 ^ w := by wr_omega
  have hrMW : rM + 2 < 2 ^ w := by wr_omega
  have hscr_le : tableLookupScratch a rN ≤ tableLookupScratch a K := by
    unfold tableLookupScratch rowIsoScratch; wr_omega
  have hscr_rNW : scratch + tableLookupScratch a rN < 2 ^ w := by wr_omega
  sep_step -- cnt := mem[tblPtr]
  have hcnt_eq : cnt = entries.length := by rw [‹cnt = _›]; rfl
  subst hcnt_eq
  sep_step -- pos := tblPtr + 1
  sep_step -- idx := 0
  wr_set perMiss := rmQueryMissPerEntry a d
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let idx := st.1; let ok_ := st.2.1; let endOut_ := st.2.2
      ⟨[a, rPos, tblPtr, outPtr, scratch,
        scratch + rowIsoScratch a rN, scratch + rowIsoScratch a rN + rN,
        entries.length, tblPtr + folioTableOff entries idx, idx, ok_, endOut_],
       idx ≤ entries.length ∧
         (∀ k (hk : k < entries.length), k < idx → rowIsoCheck a R (entries[k]'hk).1 = false),
       (entries.length - idx) * perMiss + hitBud + 40,
       [Assn.list rPos R.encode, Assn.list tblPtr (encodeFolioTable entries),
        Assn.block outPtr outCap,
        Assn.block scratch (rowIsoScratch a rN),
        Assn.block (scratch + rowIsoScratch a rN) rN,
        Assn.block (scratch + rowIsoScratch a rN + rN) (rN + rN)]⟩)
    (fun st => entries.length - st.1)
    from (0, 0, 0)
    with ⟨idx, ok_, endOut_⟩
  · have hidx_lt : idx < entries.length := by wr_omega
    wr_set e := entries[idx]'hidx_lt
    have he_mem : e ∈ entries := List.getElem_mem hidx_lt
    obtain ⟨heR, hed, hbrLen, htrLen, hjeLen, hout_e, hwLen_e⟩ := hent e he_mem
    have heN_le : e.1.graph.n ≤ K := concreteRow_n_le heR hed
    have heM_le : e.1.graph.m ≤ K * K := concreteRow_m_le heR hed
    have heNW : e.1.graph.n + 2 < 2 ^ w := by wr_omega
    have heMW : e.1.graph.m + 2 < 2 ^ w := by wr_omega
    have hsp := folioTable_split_rq entries hidx_lt
    wr_set tPre := entries.length :: (entries.take idx).flatMap fun p => p.1.encode ++ p.2.encode
    wr_set tSuf := (entries.drop (idx + 1)).flatMap fun p => p.1.encode ++ p.2.encode
    have htPre_len : tPre.length = folioTableOff entries idx := by simp [tPre, folioTableOff]; wr_omega
    have hsp2 : encodeFolioTable entries = tPre ++ (e.1.encode ++ e.2.encode) ++ tSuf := by
      dsimp only [e]; rw [hsp]
    have htbl_rejoin : Assn.list tblPtr tPre *
        Assn.list (tblPtr + folioTableOff entries idx) (e.1.encode ++ e.2.encode) *
        Assn.list (tblPtr + folioTableOff entries idx + (e.1.encode ++ e.2.encode).length) tSuf =
        Assn.list tblPtr (encodeFolioTable entries) := by
      conv_rhs => rw [hsp2, Assn.list_append, Assn.list_append, List.length_append, htPre_len, ← Nat.add_assoc]
    have htbl_len : (encodeFolioTable entries).length =
        folioTableOff entries idx + (e.1.encode ++ e.2.encode).length + tSuf.length := by
      rw [hsp2, List.length_append, List.length_append, htPre_len]
    have he_rejoin : Assn.list (tblPtr + folioTableOff entries idx) e.1.encode *
        Assn.list (tblPtr + folioTableOff entries idx + e.1.encode.length) e.2.encode =
        Assn.list (tblPtr + folioTableOff entries idx) (e.1.encode ++ e.2.encode) := by
      rw [Assn.list_append]
    have hr2W : tblPtr + folioTableOff entries idx + e.1.encode.length < 2 ^ w := by
      have : e.1.encode.length ≤ (e.1.encode ++ e.2.encode).length := by simp
      wr_omega
    have hscrIsoW : scratch + rowIsoScratch a rN < 2 ^ w := by
      unfold tableLookupScratch at hscr_rNW; wr_omega
    have hpermOutW : scratch + rowIsoScratch a rN + rN < 2 ^ w := by
      unfold tableLookupScratch at hscr_rNW; wr_omega
    have hR1mW : R.graph.m + 2 < 2 ^ w := hrMW
    sep_apply htbl_rejoin.symm
    sep_apply he_rejoin.symm
    sep_step from (a, R, e.1) -- ok := isoP(...)
    sep_apply he_rejoin
    sep_step -- if ok == 1
    · have hok1 : rowIsoCheck a R e.1 = true := by
        have h1 : (if rowIsoCheck a R e.1 = true then 1 else 0) = 1 := by
          rw [← ‹ok = if rowIsoCheck a R e.1 = true then 1 else 0›]; exact ‹ok = 1›
        cases h : rowIsoCheck a R e.1 with
        | true => rfl
        | false => rw [h] at h1; exact absurd h1 (by decide)
      have hiso_perm : isRowIsoPerm a R e.1 perm = true :=
        ‹(if rowIsoCheck a R e.1 = true then 1 else 0) = 1 → isRowIsoPerm a R e.1 perm = true› (by simp [hok1])
      have hePosFullW : tblPtr + folioTableOff entries idx + (e.1.encode ++ e.2.encode).length < 2 ^ w := by wr_omega
      have hpullScrW : scratch + rowIsoScratch a rN + rN + (rN + rN) < 2 ^ w := by
        unfold tableLookupScratch at hscr_rNW; wr_omega
      have hR1nW : R.graph.n + 2 < 2 ^ w := hrNW
      have hpermW_em : scratch + rowIsoScratch a rN + R.graph.n < 2 ^ w := hpermOutW
      have hpullW_em : scratch + rowIsoScratch a rN + rN + (R.graph.n + R.graph.n) < 2 ^ w := hpullScrW
      clear hiso hskipE hent hinv_1 hsp hsp2 hscrIsoW hr2W
      sep_step from (⟨a, R, e.1, perm, e.2, outCap⟩ : RmQueryEmitHitArgs) -- endOut := emitHitP(...)
      sep_apply htbl_rejoin
      sep_apply (Assn.list_le_block (show perm.length = rN from ‹perm.length = rN›))
      wr_set W₁ := e.2.pullback R e.1 perm
      have hW_pos : 0 < (R.encode ++ W₁.encode).length := by rw [List.length_append]; wr_omega
      have hmiss_bd := rowIsoCheckCost_le_missPer hR hRdet heR hed
      have hhit_bd := tableLookupHitCost_le_hit hR heR hR_len_le hiso_perm hbrLen htrLen hjeLen hrN_le hrM_le heN_le heM_le hwLen_e
      have hskR : skipSrcEntryCost (.inl R) ≤ 3 * rmSkipEncListsCost K + 100 := by
        unfold skipSrcEntryCost srcEntryRow rmSkipEncListsCost; dsimp only; wr_omega
      have hper_le : perMiss ≤ (entries.length - idx) * perMiss :=
        Nat.le_mul_of_pos_left perMiss (by wr_omega)
      sep_step -- return endOut
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ rPos) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ scratch) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (some W₁)) le_rfl)
      dsimp only
      sep_entail
      all_goals
        first
        | exact ⟨e, he_mem, perm, hiso_perm, rfl⟩
        | (simp [hendOut]; left; exact hr_pos)
        | (have hperZ : (perMiss : ℤ) ≤ ((entries.length : ℤ) - (idx : ℤ)) * (perMiss : ℤ) := by
             have h1 : (perMiss : ℤ) ≤ ↑(entries.length - idx) * (perMiss : ℤ) := by exact_mod_cast hper_le
             rw [Nat.cast_sub (by wr_omega)] at h1; exact h1
           dsimp only [perMiss, K] at hperZ hskR ⊢; push_cast at hperZ hmiss_bd hhit_bd hskR hhitBud ⊢; wr_omega)
    · have hok0 : rowIsoCheck a R e.1 = false := by
        have h0 : (if rowIsoCheck a R e.1 = true then 1 else 0) ≠ 1 := by
          rw [← ‹ok = if rowIsoCheck a R e.1 = true then 1 else 0›]; exact ‹ok ≠ 1›
        cases h : rowIsoCheck a R e.1 with
        | false => rfl
        | true => rw [h] at h0; exact absurd rfl h0
      sep_apply (Assn.list_le_block (show perm.length = rN from ‹perm.length = rN›))
      have heW_s : tblPtr + folioTableOff entries idx + (srcEntryWords (.inr e)).length < 2 ^ w := by
        simp only [srcEntryWords]; wr_omega
      have heLbl : (srcEntryRow (.inr e)).labels.length = (srcEntryRow (.inr e)).graph.n := heR.2.1
      -- graph size bounds in srcEntryRow form
      have heNW_s : (srcEntryRow (.inr e)).graph.n + 2 < 2 ^ w := by dsimp [srcEntryRow]; wr_omega
      have heMW_s : (srcEntryRow (.inr e)).graph.m + 2 < 2 ^ w := by dsimp [srcEntryRow]; wr_omega
      sep_step from (.inr e : ConcreteRow ⊕ (ConcreteRow × RowWitness)) -- pos := skipEntryP(1, pos)
      sep_apply htbl_rejoin
      have hpos_next : tblPtr + folioTableOff entries idx + (srcEntryWords (.inr e)).length =
          tblPtr + folioTableOff entries (idx + 1) := by
        rw [folioTableOff_succ entries hidx_lt]; simp [srcEntryWords, e]; wr_omega
      sep_step -- idx := idx + 1
      · have hmiss_bd := rowIsoCheckCost_le_missPer hR hRdet heR hed
        have hsk_eq : skipSrcEntryCost (.inr e) = skipSrcEntryCost (.inr (e.1, emptyRowWitness)) := rfl
        have hstepZ : ((entries.length : ℤ) - (idx : ℤ)) * (perMiss : ℤ) =
            (perMiss : ℤ) + ((entries.length : ℤ) - ((idx : ℤ) + 1)) * (perMiss : ℤ) := by
          ring
        rw [hsk_eq]; dsimp only [perMiss] at hstepZ ⊢; push_cast at hstepZ hmiss_bd ⊢; wr_omega
      · intro k hk hlt
        by_cases hki : k = idx
        · subst hki; exact hok0
        · exact hinv_1 k hk (by wr_omega)
  · have hidx_eq : idx = entries.length := by wr_omega
    subst hidx_eq
    have hmiss : TableLookupResult a R entries none := fun e he => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact hinv_1 k hk hk
    sep_step -- return outPtr
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ rPos) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ scratch) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (none : Option RowWitness)) le_rfl)
    dsimp only
    simp only [Assn.list_nil, List.length_nil, Nat.add_zero, Nat.sub_zero, mul_one]
    sep_entail

theorem rmQueryCheckOneRow_meets {w : ℕ} {prog : Program} {f loopP : ℕ}
    (hproc : prog.procs[f]? = some (rmQueryCheckOneRowProg loopP))
    (hloop : Meets w prog loopP (rmQueryCheckOneRowLoopSpec w)) :
    Meets w prog f (rmQueryCheckOneRowSpec w) := by
  sep_enter x with hR hRdet hentLen hent hhitBud hrW htblW houtW hscrW hcntW h2adW haW
  rcases x with ⟨a, d, R, entries, outCap, hitBud⟩
  dsimp only at hR hRdet hentLen hent hhitBud hrW htblW houtW hscrW hcntW h2adW haW ⊢
  wr_set K := a + d
  wr_set rN := R.graph.n
  have hrN_le : rN ≤ K := concreteRow_n_le hR hRdet
  have hrN_sq : rN * rN ≤ K * K := Nat.mul_le_mul hrN_le hrN_le
  have hr_pos : 1 ≤ R.encode.length := R.encode_length_pos
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hscr_le : tableLookupScratch a rN ≤ tableLookupScratch a K := by
    unfold tableLookupScratch rowIsoScratch; wr_omega
  have hscr_rNW : scratch + tableLookupScratch a rN < 2 ^ w := by wr_omega
  have hscr_rrW : scratch + rN * rN < 2 ^ w := by
    unfold tableLookupScratch rowIsoScratch at hscr_rNW; wr_omega
  have hscr_2rrW : scratch + rN * rN + rN * rN < 2 ^ w := by
    unfold tableLookupScratch rowIsoScratch at hscr_rNW; wr_omega
  sep_apply (queryScratch_split a rN K scratch hrN_le)
  sep_step -- rN := mem[rPos]
  have hrN1_eq : rN_1 = rN := by rw [‹rN_1 = _›]; rfl
  subst hrN1_eq
  sep_step -- permBuf := scratch + rN * rN + rN * rN
  have hpb_aW : permBuf + a < 2 ^ w := by
    rw [‹permBuf = _›]; unfold tableLookupScratch rowIsoScratch at hscr_rNW; wr_omega
  have hpb_aaW : permBuf + a + a < 2 ^ w := by
    rw [‹permBuf = _›]; unfold tableLookupScratch rowIsoScratch at hscr_rNW; wr_omega
  sep_step -- permBuf := permBuf + a + a
  have hperm_eq : permBuf_1 = scratch + rowIsoScratch a rN := by
    rw [‹permBuf_1 = _›, ‹permBuf = _›]; unfold rowIsoScratch; wr_omega
  subst hperm_eq
  have hpull_W : scratch + rowIsoScratch a rN + rN < 2 ^ w := by
    unfold tableLookupScratch rowIsoScratch at hscr_rNW; wr_omega
  sep_step -- pullScr := permBuf + rN
  sep_step from (⟨a, d, R, entries, outCap, hitBud⟩ : RmQueryCheckArgs)
    with hres_end hres_some hres_lu -- res := loopP(...)
  sep_apply (queryScratch_split a rN K scratch hrN_le).symm
  sep_step -- return res
  · unfold rmQueryOneRowMissCost
    have hmul : entries.length * rmQueryMissPerEntry a d ≤ gfNumRowsBound a d * rmQueryMissPerEntry a d :=
      Nat.mul_le_mul_right _ hentLen
    have hmulZ : (↑entries.length : ℤ) * (rmQueryMissPerEntry a d : ℤ) ≤
        ↑(gfNumRowsBound a d) * (rmQueryMissPerEntry a d : ℤ) := by
      exact_mod_cast hmul
    push_cast at hmulZ ⊢; wr_omega

/-! ## Section 3: Scanning `allowed` with at most one hit (`rmQueryScanProg`) -/

/-- Scans `encodeConcreteRows allowed` at `alPtr` against `encodeFolioTable entries` at `tblPtr`.
Stops immediately on the first hit (`outPtr < endOut`), paying the `O_{a,d}(G.size + 1)` pullback
cost at most ONCE across the entire list `allowed`. -/
wram_def rmQueryScanProg (checkOneP skipEntryP : ℕ) (a, alPtr, tblPtr, outPtr, scratch) {
  alCnt := mem[alPtr]
  rPos := alPtr + 1
  k := 0
  while k < alCnt {
    endOut := checkOneP(a, rPos, tblPtr, outPtr, scratch)
    if outPtr < endOut {
      return endOut
    } else {
      rPos := skipEntryP(0, rPos)
      k := k + 1
    }
  }
  return outPtr
}

structure RmQueryScanArgs where
  a : ℕ
  d : ℕ
  allowed : List ConcreteRow
  entries : List (ConcreteRow × RowWitness)
  outCap : ℕ

def rmQueryScanCost (a d alCnt tblLen : ℕ) : ℕ :=
  alCnt * (rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost (a + d) + 180) +
  rmQueryHitCost a d tblLen + 100

def rmQueryScanSpec (w : ℕ) : Spec RmQueryScanArgs where
  pre := fun x args => ⨆ (alPtr : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let a := x.a; let d := x.d; let allowed := x.allowed; let entries := x.entries
    ⌜args = [a, alPtr, tblPtr, outPtr, scratch] ∧
      (∀ R ∈ allowed, R.IsValid a ∧ R.detail ≤ d) ∧
      entries.length ≤ gfNumRowsBound a d ∧
      (∀ e ∈ entries, e.1.IsValid a ∧ e.1.detail ≤ d ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧
        maxRowBufLen a d + e.2.encode.length ≤ x.outCap ∧
        e.2.encode.length ≤ (encodeFolioTable entries).length) ∧
      alPtr + (encodeConcreteRows allowed).length < 2 ^ w ∧
      tblPtr + (encodeFolioTable entries).length < 2 ^ w ∧
      outPtr + x.outCap < 2 ^ w ∧
      scratch + tableLookupScratch a (a + d) < 2 ^ w ∧
      entries.length + 2 < 2 ^ w ∧
      (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
      a + 2 < 2 ^ w⌝ *
    Assn.list alPtr (encodeConcreteRows allowed) *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.block outPtr x.outCap *
    Assn.block scratch (tableLookupScratch a (a + d)) *
    $ ((rmQueryScanCost a d allowed.length (encodeFolioTable entries).length : ℕ) : ℤ)
  post := fun x args endOut => ⨆ (alPtr : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ)
      (res : Option (ConcreteRow × RowWitness)),
    ⌜args = [x.a, alPtr, tblPtr, outPtr, scratch] ∧
      endOut = outPtr + (rootedQueryWords res).length ∧
      (match res with
       | some (R, W) => R ∈ x.allowed ∧ TableLookupResult x.a R x.entries (some W)
       | none => ∀ R ∈ x.allowed, TableLookupResult x.a R x.entries none)⌝ *
    Assn.list alPtr (encodeConcreteRows x.allowed) *
    Assn.list tblPtr (encodeFolioTable x.entries) *
    Assn.list outPtr (rootedQueryWords res) *
    Assn.block (outPtr + (rootedQueryWords res).length) (x.outCap - (rootedQueryWords res).length) *
    Assn.block scratch (tableLookupScratch x.a (x.a + x.d))

theorem rmQueryScan_meets {w : ℕ} {prog : Program} {f checkOneP skipEntryP : ℕ}
    (hproc : prog.procs[f]? = some (rmQueryScanProg checkOneP skipEntryP))
    (hchk : Meets w prog checkOneP (rmQueryCheckOneRowSpec w))
    (hskipE : Meets w prog skipEntryP ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent)) :
    Meets w prog f (rmQueryScanSpec w) := by
  sep_enter x with hAl hentLen hent halW htblW houtW hscrW hcntW h2adW haW
  rcases x with ⟨a, d, allowed, entries, outCap⟩
  dsimp only at hAl hentLen hent halW htblW houtW hscrW hcntW h2adW haW ⊢
  wr_set K := a + d
  wr_set hitBud := rmQueryHitCost a d (encodeFolioTable entries).length
  wr_set perRow := rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K + 180
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hal_pos : 1 ≤ (encodeConcreteRows allowed).length := by simp [encodeConcreteRows]
  have halCntW : allowed.length < 2 ^ w := lt_of_lt_of_le (encodeConcreteRows_length_ge allowed) (by wr_omega)
  sep_step -- alCnt := mem[alPtr]
  have halCnt_eq : alCnt = allowed.length := by rw [‹alCnt = _›]; rfl
  subst halCnt_eq
  sep_step -- rPos := alPtr + 1
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let k := st.1; let endOut_ := st.2
      ⟨[a, alPtr, tblPtr, outPtr, scratch, allowed.length, alPtr + concreteRowsOff allowed k, k, endOut_],
       k ≤ allowed.length ∧
         (∀ j (hj : j < allowed.length), j < k → TableLookupResult a (allowed[j]'hj) entries none),
       (allowed.length - k) * perRow + hitBud + 40,
       [Assn.list alPtr (encodeConcreteRows allowed), Assn.list tblPtr (encodeFolioTable entries),
        Assn.block outPtr outCap, Assn.block scratch (tableLookupScratch a K)]⟩)
    (fun st => allowed.length - st.1)
    from (0, 0)
    with ⟨k, endOut_⟩
  · have hk_lt : k < allowed.length := by wr_omega
    wr_set R := allowed[k]'hk_lt
    have hR_mem : R ∈ allowed := List.getElem_mem hk_lt
    obtain ⟨hR_val, hR_det⟩ := hAl R hR_mem
    have hR_len_le : R.encode.length ≤ maxRowBufLen a d := concreteRow_encode_len_le_max hR_val hR_det
    have hRn_le : R.graph.n ≤ K := concreteRow_n_le hR_val hR_det
    have hRm_le : R.graph.m ≤ K * K := concreteRow_m_le hR_val hR_det
    have hsp := concreteRows_split allowed hk_lt
    wr_set aPre := allowed.length :: (allowed.take k).flatMap ConcreteRow.encode
    wr_set aSuf := (allowed.drop (k + 1)).flatMap ConcreteRow.encode
    have haPre_len : aPre.length = concreteRowsOff allowed k := by simp [aPre, concreteRowsOff]; wr_omega
    have hsp2 : encodeConcreteRows allowed = aPre ++ R.encode ++ aSuf := by
      dsimp only [R]; rw [hsp]
    have hal_rejoin : Assn.list alPtr aPre *
        Assn.list (alPtr + concreteRowsOff allowed k) R.encode *
        Assn.list (alPtr + concreteRowsOff allowed k + R.encode.length) aSuf =
        Assn.list alPtr (encodeConcreteRows allowed) := by
      conv_rhs => rw [hsp2, Assn.list_append, Assn.list_append, List.length_append, haPre_len, ← Nat.add_assoc]
    have hal_len : (encodeConcreteRows allowed).length =
        concreteRowsOff allowed k + R.encode.length + aSuf.length := by
      rw [hsp2, List.length_append, List.length_append, haPre_len]
    sep_apply hal_rejoin.symm
    have hent_R : ∀ e ∈ entries, e.1.IsValid a ∧ e.1.detail ≤ d ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧
        R.encode.length + e.2.encode.length ≤ outCap ∧
        e.2.encode.length ≤ (encodeFolioTable entries).length := fun e he => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hent e he
      exact ⟨h1, h2, h3, h4, h5, by wr_omega, h7⟩
    sep_step from (⟨a, d, R, entries, outCap, hitBud⟩ : RmQueryCheckArgs) -- endOut := checkOneP(...)
    have hend_eq : endOut = outPtr + (match res with | some W => R.encode ++ W.encode | none => []).length :=
      ‹endOut = outPtr + _›
    have hres_tr : TableLookupResult a R entries res := ‹TableLookupResult a R entries res›
    sep_step -- if outPtr < endOut
    · cases hres : res with
      | none => simp [hres] at hend_eq; wr_omega
      | some W =>
        rw [hres] at hres_tr hend_eq
        sep_apply hal_rejoin
        have hper_le : perRow ≤ (allowed.length - k) * perRow :=
          Nat.le_mul_of_pos_left perRow (by wr_omega)
        sep_step -- return endOut
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ alPtr) le_rfl)
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ scratch) le_rfl)
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (some (R, W))) le_rfl)
        dsimp only [rootedQueryWords]
        sep_entail
        all_goals
          have hperZ : (perRow : ℤ) ≤ ((allowed.length : ℤ) - (k : ℤ)) * (perRow : ℤ) := by
            have h1 : (perRow : ℤ) ≤ ↑(allowed.length - k) * (perRow : ℤ) := by exact_mod_cast hper_le
            rw [Nat.cast_sub (by wr_omega)] at h1; exact h1
          dsimp only [perRow, hitBud] at hperZ ⊢; push_cast at hperZ ⊢; wr_omega
    · cases hres : res with
      | some W =>
        have hpos : 0 < (R.encode ++ W.encode).length := by rw [List.length_append]; have := R.encode_length_pos; wr_omega
        rw [hres] at hend_eq; dsimp only at hend_eq; wr_omega
      | none =>
        rw [hres] at hres_tr hend_eq
        sep_apply (show Assn.list outPtr [] * Assn.block (outPtr + ([] : List ℕ).length) (outCap - ([] : List ℕ).length) =
            Assn.block outPtr outCap by simp [Assn.list_nil])
        have hRnW : R.graph.n + 2 < 2 ^ w := by wr_omega
        have hRmW : R.graph.m + 2 < 2 ^ w := by wr_omega
        -- graph size bounds in srcEntryRow form
        have hRnW_s : (srcEntryRow (.inl R)).graph.n + 2 < 2 ^ w := hRnW
        have hRmW_s : (srcEntryRow (.inl R)).graph.m + 2 < 2 ^ w := hRmW
        have hRlbl : (srcEntryRow (.inl R)).labels.length = (srcEntryRow (.inl R)).graph.n := hR_val.2.1
        have hrW_k : alPtr + concreteRowsOff allowed k + (srcEntryWords (.inl R)).length < 2 ^ w := by
          simp only [srcEntryWords]; wr_omega
        sep_step from (.inl R : ConcreteRow ⊕ (ConcreteRow × RowWitness)) -- rPos := skipEntryP(0, rPos)
        sep_apply hal_rejoin
        have hrPos_next : alPtr + concreteRowsOff allowed k + (srcEntryWords (.inl R)).length =
            alPtr + concreteRowsOff allowed (k + 1) := by
          rw [concreteRowsOff_succ allowed hk_lt]; simp [srcEntryWords, R]; wr_omega
        sep_step -- k := k + 1
        · have hsk : skipSrcEntryCost (.inl R) ≤ 3 * rmSkipEncListsCost K + 100 := by
            unfold skipSrcEntryCost srcEntryRow rmSkipEncListsCost; dsimp only; wr_omega
          have hstepZ : ((allowed.length : ℤ) - (k : ℤ)) * (perRow : ℤ) =
              (perRow : ℤ) + ((allowed.length : ℤ) - ((k : ℤ) + 1)) * (perRow : ℤ) := by ring
          dsimp only [perRow, hitBud] at hstepZ ⊢; push_cast at hstepZ hsk ⊢; wr_omega
        · intro j hj hlt
          by_cases hjk : j = k
          · subst hjk; exact hres_tr
          · exact hinv_1 j hj (by wr_omega)
  · have hk_eq : k = allowed.length := by wr_omega
    subst hk_eq
    have hmiss : ∀ R ∈ allowed, TableLookupResult a R entries none := fun R hR => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR
      exact hinv_1 j hj hj
    sep_step -- return outPtr
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ alPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ scratch) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (none : Option (ConcreteRow × RowWitness))) le_rfl)
    dsimp only [rootedQueryWords]
    simp only [Assn.list_nil, List.length_nil, Nat.add_zero, Nat.sub_zero, mul_one]
    sep_entail
  · unfold rmQueryScanCost
    dsimp only [perRow, hitBud, K]; push_cast; simp only [sub_zero]; wr_omega

/-! ## Section 4: Top-level Request (ii) Query (`rmQueryProg`) -/

/-- Helper for `rmQueryProg`: computes `outCap` and `scrSz`, invokes `scanP`, writes `(v1, endOut - v1)`
at `(hp, hp + 1)`, and returns `v1 + outCap + scrSz`. -/
wram_def rmQueryRunScanProg (scanP : ℕ) (a, d, alPtr, tblPtr, tblLen, v1, hp) {
  k := a + d
  k2 := k * k
  outCap := 3 + k2 + k2
  outCap := outCap + k + k
  outCap := outCap + a + tblLen
  scrSz := k2 + k2 + a
  scrSz := scrSz + a + k
  scrSz := scrSz + k + k
  endOut := scanP(a, alPtr, tblPtr, v1, v1 + outCap)
  mem[hp] := v1
  mem[hp + 1] := endOut - v1
  vEnd := v1 + outCap + scrSz
  return vEnd
}

/-- Top-level **Lemma 14.1, request (ii)** procedure: computes the full folio table via `recFullP`,
then scans `allowed` via `runScanP` in strictly linear time `O_{a,d}(G.size + |encodeConcreteRows allowed| + 1)`. -/
wram_def rmQueryProg (recFullP runScanP : ℕ) (d, g, xPtr, a, alPtr, hp) {
  v1 := recFullP(d, g, xPtr, a, hp + 2)
  tblPtr := mem[hp + 2]
  tblLen := mem[hp + 3]
  vEnd := runScanP(a, d, alPtr, tblPtr, tblLen, v1, hp)
  return vEnd
}

/-- Combined `AlmostLinear` budget for request (ii) query built over any monotone `T_full`. -/
def rmQueryBudget (T_full : ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) (N : ℕ) : ℕ :=
  T_full p N + rmQueryLinConst p.1 p.2 * (N + 1)

theorem almostLinear_rmQueryBudget {T_full : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_full) :
    AlmostLinear (rmQueryBudget T_full) := by
  have hlin : AlmostLinear (fun (p : ℕ × ℕ) (N : ℕ) => rmQueryLinConst p.1 p.2 * (N + 1)) := by
    refine ⟨fun p _ => rmQueryLinConst p.1 p.2, computable_rmQueryLinConst.comp Computable.fst, ?_⟩
    intro p N k
    have h1 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
      have hge1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
      have hexp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        wr_linarith
      calc ((N : ℝ) + 1) ≤ ((N : ℝ) + 2) ^ (1 : ℝ) := by simp
        _ ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le hge1 hexp
    have hc : (0 : ℝ) ≤ (rmQueryLinConst p.1 p.2 : ℝ) := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left h1 hc
  exact hT.add hlin

private lemma queryResult_of_scan {G : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {allowed : List ConcreteRow} {entries : List (ConcreteRow × RowWitness)}
    {res : Option (ConcreteRow × RowWitness)}
    (hft : IsFolioTable G X hnd d entries)
    (hAl : ∀ R ∈ allowed, R.IsValid X.length ∧ R.detail ≤ d)
    (hscan : match res with
      | some (R, W) => R ∈ allowed ∧ TableLookupResult X.length R entries (some W)
      | none => ∀ R ∈ allowed, TableLookupResult X.length R entries none) :
    RootedQueryResult G X hnd allowed res := by
  cases res with
  | some p =>
    obtain ⟨R, W⟩ := p
    obtain ⟨hR_mem, e, he_mem, perm, hiso, rfl⟩ := hscan
    obtain ⟨hR_val, _⟩ := hAl R hR_mem
    obtain ⟨heR, _, heW⟩ := hft.1 e he_mem
    exact ⟨hR_mem, RowWitness.pullback_isValid hnd hR_val heR hiso heW⟩
  | none =>
    intro R hR_mem hR_val hMod
    have hdet := (hAl R hR_mem).2
    have hmem : (⟦R.toRow X hnd hR_val⟧ : RowClass X.toFinset) ∈ folio G X.toFinset d :=
      ⟨by change (R.toRow X hnd hR_val).detail ≤ d; rw [ConcreteRow.toRow_detail]; wr_omega, hMod⟩
    obtain ⟨e, he_mem, heR', hfeq⟩ := hft.2.2 ⟦R.toRow X hnd hR_val⟧ hmem
    obtain ⟨heR, _, _⟩ := hft.1 e he_mem
    have heqv : RowEquiv (R.toRow X hnd hR_val) (e.1.toRow X hnd heR) :=
      ⟨(Classical.choice (Quotient.exact hfeq)).symm⟩
    have htrue : rowIsoCheck X.length R e.1 = true :=
      (rowIsoCheck_eq_true_iff hnd hR_val heR).mpr heqv
    have hfalse := hscan R hR_mem e he_mem
    rw [htrue] at hfalse; cases hfalse

private lemma rmQuery_pre_blk {hp tblPtr tblLen v1 : ℕ} {xs : List ℕ}
    (hxs : xs.length = tblLen) (hlo : hp + 2 + 2 ≤ tblPtr) (hhi : tblPtr + tblLen ≤ v1) :
    (hp + 2 ↦ tblPtr) * (hp + 3 ↦ tblLen) *
    Assn.block (hp + 2 + 2) (tblPtr - (hp + 2 + 2)) *
    Assn.list tblPtr xs *
    Assn.block (tblPtr + tblLen) (v1 - (tblPtr + tblLen)) ≤
    Assn.block (hp + 2) (v1 - (hp + 2)) := by
  calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 3) 1 *
            Assn.block (hp + 2 + 2) (tblPtr - (hp + 2 + 2)) *
            Assn.block tblPtr tblLen *
            Assn.block (tblPtr + tblLen) (v1 - (tblPtr + tblLen)) := by
          gcongr
          · exact pt_le_block_rq _ _
          · exact pt_le_block_rq _ _
          · exact Assn.list_le_block hxs
    _ = Assn.block (hp + 2) (v1 - (hp + 2)) := by
          rw [block_merge_rq (by wr_omega), block_merge_rq (by wr_omega),
            block_merge_rq (by wr_omega), block_merge_rq (by wr_omega)]
          congr 1; wr_omega

private lemma rmQuery_cr_ok {a d alCnt tblLen gSz alLen tF bud : ℕ}
    (hal_lt : alCnt ≤ gSz + alLen + 1)
    (htblLen_le : tblLen ≤ folioTableEncConst a d * (gSz + 1))
    (hbud : tF + rmQueryLinConst a d * (gSz + alLen + 1) ≤ bud) :
    (tF : ℤ) + (rmQueryScanCost a d alCnt tblLen : ℤ) + 200 ≤ (bud : ℤ) := by
  wr_set K := a + d
  wr_set Ntot := gSz + alLen
  wr_set qC := rmQueryLinConst a d
  have hhit_le : rmQueryHitCost a d tblLen ≤
      (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
       50 * folioTableEncConst a d + 120 * K + (K * K) * (80 * (K * K) + 90) + 1800) * (Ntot + 1) := by
    have h1 : 50 * tblLen ≤ 50 * folioTableEncConst a d * (Ntot + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 50 (le_trans htblLen_le (Nat.mul_le_mul_left _ (by dsimp only [Ntot]; wr_omega)))
    have hconst := Nat.le_mul_of_pos_right
      (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
       120 * K + (K * K) * (80 * (K * K) + 90) + 1800) (show 0 < Ntot + 1 by wr_omega)
    have hdist : (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
       50 * folioTableEncConst a d + 120 * K + (K * K) * (80 * (K * K) + 90) + 1800) * (Ntot + 1) =
       (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
       120 * K + (K * K) * (80 * (K * K) + 90) + 1800) * (Ntot + 1) +
       50 * folioTableEncConst a d * (Ntot + 1) := by ring
    unfold rmQueryHitCost; dsimp only [K] at h1 hconst hdist ⊢; wr_omega
  have hscan_le : rmQueryScanCost a d alCnt tblLen + 200 ≤ qC * (Ntot + 1) := by
    have h1 : alCnt * (rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K + 180) ≤
        (rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K + 180) * (Ntot + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hal_lt
    have h300 : 300 ≤ 300 * (Ntot + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    have hsum_c : (rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K + 180) +
        (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
         50 * folioTableEncConst a d + 120 * K + (K * K) * (80 * (K * K) + 90) + 1800) + 300 ≤ qC := by
      dsimp only [qC, rmQueryLinConst, K]; wr_omega
    have hmul := Nat.mul_le_mul_right (Ntot + 1) hsum_c
    have hdist : ((rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K + 180) +
        (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
         50 * folioTableEncConst a d + 120 * K + (K * K) * (80 * (K * K) + 90) + 1800) + 300) * (Ntot + 1) =
        (rmQueryOneRowMissCost a d + 3 * rmSkipEncListsCost K + 180) * (Ntot + 1) +
        (20 * maxRowBufLen a d + 4 * rmSkipEncListsCost K + 2 * indexEncListsCost K +
         50 * folioTableEncConst a d + 120 * K + (K * K) * (80 * (K * K) + 90) + 1800) * (Ntot + 1) +
        300 * (Ntot + 1) := by ring
    unfold rmQueryScanCost; dsimp only [K] at h1 hhit_le hmul hdist ⊢; wr_linarith only [h1, hhit_le, h300, hmul, hdist]
  have htot : tF + rmQueryScanCost a d alCnt tblLen + 200 ≤ bud := by wr_omega
  have htotZ := Nat.cast_le (α := ℤ).mpr htot
  rw [Nat.cast_add, Nat.cast_add] at htotZ
  exact htotZ

structure RmQueryRunScanArgs where
  a : ℕ
  d : ℕ
  allowed : List ConcreteRow
  entries : List (ConcreteRow × RowWitness)
  v1 : ℕ
  hp : ℕ

def rmQueryRunScanSpec (w : ℕ) : Spec RmQueryRunScanArgs where
  pre := fun x args => ⨆ (alPtr : ℕ) (tblPtr : ℕ),
    let a := x.a; let d := x.d; let allowed := x.allowed; let entries := x.entries
    let K := a + d
    let tblLen := (encodeFolioTable entries).length
    let outCap := maxRowBufLen a d + tblLen
    let scrSz := tableLookupScratch a K
    ⌜args = [a, d, alPtr, tblPtr, tblLen, x.v1, x.hp] ∧
      (∀ R ∈ allowed, R.IsValid a ∧ R.detail ≤ d) ∧
      entries.length ≤ gfNumRowsBound a d ∧
      (∀ e ∈ entries, e.1.IsValid a ∧ e.1.detail ≤ d ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧
        maxRowBufLen a d + e.2.encode.length ≤ outCap ∧
        e.2.encode.length ≤ tblLen) ∧
      alPtr + (encodeConcreteRows allowed).length < 2 ^ w ∧
      tblPtr + tblLen < 2 ^ w ∧
      x.v1 + outCap + scrSz < 2 ^ w ∧
      x.hp + 2 < 2 ^ w ∧
      entries.length + 2 < 2 ^ w ∧
      K * K * 2 + 4 * K + 10 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list alPtr (encodeConcreteRows allowed) *
    Assn.list tblPtr (encodeFolioTable entries) *
    (x.hp ↦ 0) * (x.hp + 1 ↦ 0) *
    Assn.block x.v1 outCap *
    Assn.block (x.v1 + outCap) scrSz *
    $ ((rmQueryScanCost a d allowed.length tblLen + 120 : ℕ) : ℤ)
  post := fun x args vEnd => ⨆ (alPtr : ℕ) (tblPtr : ℕ) (res : Option (ConcreteRow × RowWitness)),
    let a := x.a; let d := x.d; let allowed := x.allowed; let entries := x.entries
    let K := a + d
    let tblLen := (encodeFolioTable entries).length
    let outCap := maxRowBufLen a d + tblLen
    let scrSz := tableLookupScratch a K
    ⌜args = [a, d, alPtr, tblPtr, tblLen, x.v1, x.hp] ∧
      vEnd = x.v1 + outCap + scrSz ∧
      (rootedQueryWords res).length ≤ outCap ∧
      (match res with
       | some (R, W) => R ∈ allowed ∧ TableLookupResult a R entries (some W)
       | none => ∀ R ∈ allowed, TableLookupResult a R entries none)⌝ *
    Assn.list alPtr (encodeConcreteRows allowed) *
    Assn.list tblPtr (encodeFolioTable entries) *
    (x.hp ↦ x.v1) * (x.hp + 1 ↦ (rootedQueryWords res).length) *
    Assn.list x.v1 (rootedQueryWords res) *
    Assn.block (x.v1 + (rootedQueryWords res).length) (vEnd - (x.v1 + (rootedQueryWords res).length))

theorem rmQueryRunScan_meets {w : ℕ} {prog : Program} {f scanP : ℕ}
    (hproc : prog.procs[f]? = some (rmQueryRunScanProg scanP))
    (hscan : Meets w prog scanP (rmQueryScanSpec w)) :
    Meets w prog f (rmQueryRunScanSpec w) := by
  sep_enter x with hAl hentLen hent halW htblW hvEndW hhpW hentCntW h2adW haW
  rcases x with ⟨a, d, allowed, entries, v1, hp⟩
  dsimp only at hAl hentLen hent halW htblW hvEndW hhpW hentCntW h2adW haW ⊢
  wr_set K := a + d
  wr_set tblLen := (encodeFolioTable entries).length
  wr_set outCapV := maxRowBufLen a d + tblLen
  wr_set scrSzV := tableLookupScratch a K
  have hmrb_eq : maxRowBufLen a d = 3 + K * K + K * K + K + K + a := by
    unfold maxRowBufLen; dsimp only [K]; ring
  have hscr_eq : tableLookupScratch a K = K * K + K * K + a + a + K + K + K := by
    unfold tableLookupScratch rowIsoScratch; ring
  have hK_W : a + d < 2 ^ w := by dsimp only [K] at h2adW; wr_omega
  have hK2_W : (a + d) * (a + d) < 2 ^ w := by dsimp only [K] at h2adW; wr_omega
  have h3kkW : 3 + (a + d) * (a + d) + (a + d) * (a + d) < 2 ^ w := by dsimp only [K] at h2adW; wr_omega
  have h3kk2kW : 3 + (a + d) * (a + d) + (a + d) * (a + d) + (a + d) + (a + d) < 2 ^ w := by dsimp only [K] at h2adW; wr_omega
  have houtCap_eq : 3 + (a + d) * (a + d) + (a + d) * (a + d) + (a + d) + (a + d) + a + tblLen = outCapV := by
    dsimp only [outCapV, K] at hmrb_eq ⊢; wr_omega
  have hscrSz_eq : (a + d) * (a + d) + (a + d) * (a + d) + a + a + (a + d) + (a + d) + (a + d) = scrSzV := by
    dsimp only [scrSzV, K] at hscr_eq ⊢; wr_omega
  have hv1_out_eq : v1 + (3 + (a + d) * (a + d) + (a + d) * (a + d) + (a + d) + (a + d) + a + tblLen) = v1 + outCapV := by wr_omega
  have hvEnd_eq : v1 + (3 + (a + d) * (a + d) + (a + d) * (a + d) + (a + d) + (a + d) + a + tblLen) +
      ((a + d) * (a + d) + (a + d) * (a + d) + a + a + (a + d) + (a + d) + (a + d)) = v1 + outCapV + scrSzV := by wr_omega
  have h2kkaW : (a + d) * (a + d) + (a + d) * (a + d) + a < 2 ^ w := by dsimp only [K] at h2adW; wr_omega
  have h2kk2akW : (a + d) * (a + d) + (a + d) * (a + d) + a + a + (a + d) < 2 ^ w := by dsimp only [K] at h2adW; wr_omega
  have houtCapW : outCapV < 2 ^ w := by wr_omega
  have hscrSzW : scrSzV < 2 ^ w := by wr_omega
  have hv1OutW : v1 + outCapV < 2 ^ w := by wr_omega
  have hv1W : v1 < 2 ^ w := by wr_omega
  have hhp0W : hp < 2 ^ w := by wr_omega
  have hhp1W : hp + 1 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- k := a + d
  sep_step -- k2 := k * k
  sep_step -- outCap := 3 + k2 + k2
  sep_step -- outCap := outCap + k + k
  sep_step -- outCap := outCap + a + tblLen
  sep_step -- scrSz := k2 + k2 + a
  sep_step -- scrSz := scrSz + a + k
  sep_step -- scrSz := scrSz + k + k
  have houtCap_val : outCap_2 = outCapV := by
    rw [houtCap_2, houtCap_1, houtCap, hk2]; dsimp only [outCapV, K] at hmrb_eq ⊢; wr_omega
  have hscrSz_val : scrSz_2 = scrSzV := by
    rw [hscrSz_2, hscrSz_1, hscrSz, hk2]; dsimp only [scrSzV, K] at hscr_eq ⊢; wr_omega
  clear houtCap_2 houtCap_1 houtCap hscrSz_2 hscrSz_1 hscrSz hk2
  subst houtCap_val
  subst hscrSz_val
  sep_step from (⟨a, d, allowed, entries, outCapV⟩ : RmQueryScanArgs)
    with hscan_res hend_eq -- endOut := scanP(...)
  have hw_le_out : (rootedQueryWords res).length ≤ outCapV := by
    cases res with
    | none => simp [rootedQueryWords]
    | some p =>
      obtain ⟨R, W⟩ := p
      obtain ⟨hR_mem, e, he_mem, perm, hiso, rfl⟩ := hscan_res
      obtain ⟨hR_val, hR_det⟩ := hAl R hR_mem
      obtain ⟨heR, _, heBr, heTr, heJn, _, heLen⟩ := hent e he_mem
      have h1 := concreteRow_encode_len_le_max hR_val hR_det
      have h2 := pullback_encode_length_eq hR_val heR hiso heBr heTr heJn
        (rowIsoPerm_edges_match hR_val heR hiso).1
      simp only [rootedQueryWords, List.length_append]
      dsimp only [outCapV]; wr_omega
  sep_step -- mem[hp] := v1
  sep_step -- mem[hp + 1] := endOut - v1
  have hsub_len : endOut - v1 = (rootedQueryWords res).length := by wr_omega
  sep_apply (congrArg (fun k => hp + 1 ↦ k) hsub_len)
  sep_step -- vEnd := v1 + outCap + scrSz
  have hpost_blk :
      Assn.block (v1 + (rootedQueryWords res).length) (outCapV - (rootedQueryWords res).length) *
      Assn.block (v1 + outCapV) scrSzV =
      Assn.block (v1 + (rootedQueryWords res).length) (v1 + outCapV + scrSzV - (v1 + (rootedQueryWords res).length)) := by
    rw [block_merge_rq (by wr_omega)]; congr 1; wr_omega
  sep_apply hpost_blk
  clear hscan hent hAl hpost_blk hmrb_eq hscr_eq
  sep_step -- return vEnd
  · dsimp only [tblLen]; wr_omega

theorem rmQuery_meets {w : ℕ} {T_full : ℕ × ℕ → ℕ → ℕ}
    (hT_mono : ∀ p {N₁ N₂}, N₁ ≤ N₂ → T_full p N₁ ≤ T_full p N₂)
    {prog : Program} {f recFullP runScanP : ℕ}
    (hproc : prog.procs[f]? = some (rmQueryProg recFullP runScanP))
    (hrec : Meets w prog recFullP (rootedFolioSpec w T_full))
    (hrunScan : Meets w prog runScanP (rmQueryRunScanSpec w)) :
    Meets w prog f (rootedQuerySpec w (rmQueryBudget T_full)) := by
  sep_enter ⟨d, G, X, allowed, r⟩ with hG hX_nd hX_lt hAl hgW hxW halW hhpW
  wr_set a := X.length
  wr_set K := a + d
  wr_set alLen := (encodeConcreteRows allowed).length
  wr_set Ntot := G.size + alLen
  wr_set tF := T_full (a, d) G.size
  wr_set qC := rmQueryLinConst a d
  wr_set bud := rmQueryBudget T_full (a, d) Ntot
  have htF_le : tF ≤ T_full (a, d) Ntot := hT_mono (a, d) (by dsimp only [Ntot]; wr_omega)
  have hbud_eq : bud = T_full (a, d) Ntot + qC * (Ntot + 1) := rfl
  have hqC_ge_4000 : 4000 ≤ qC := by dsimp only [qC, rmQueryLinConst]; wr_omega
  have hqC_lt : qC * (Ntot + 1) < 2 ^ w := by wr_omega
  have hqC_lt1 : qC < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by wr_omega)) hqC_lt
  have h2adW : K * K * 2 + 4 * K + 10 < 2 ^ w := by
    have h1 : 120 * K + (K * K) * (80 * (K * K) + 90) + 4000 ≤ qC := by
      dsimp only [qC, rmQueryLinConst, K]; wr_omega
    have h2 : K * K * 2 + 4 * K + 10 ≤ 120 * K + (K * K) * (80 * (K * K) + 90) + 4000 := by
      have : K * K * 90 ≤ (K * K) * (80 * (K * K) + 90) := Nat.mul_le_mul_left _ (by wr_omega)
      wr_omega
    wr_omega
  have haW : a + 2 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw3 : 3 < 2 ^ w := by wr_omega
  have h4000_le : 4000 ≤ qC * (Ntot + 1) := le_trans hqC_ge_4000 (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hhp2W : hp + 2 < 2 ^ w := by wr_omega
  have hhp3W : hp + 3 < 2 ^ w := by wr_omega
  wr_set remAfterRec := bud - (2 + tF)
  have hsp_rec : bud + r = 2 + (tF + (remAfterRec + r)) := by
    dsimp only [remAfterRec]; wr_omega
  have hrec_fit : hp + 2 + T_full (X.length, d) G.size + (remAfterRec + r) < 2 ^ w := by
    dsimp only [a, tF, remAfterRec] at hhpW hsp_rec ⊢; wr_omega
  sep_apply (congrArg (Assn.free hp) hsp_rec)
  sep_apply free_split_rq hp 2 _
  sep_apply free_two_rq hp
  sep_step from (d, G, X, remAfterRec + r) with htbl_lo htbl_hi hv1_le hft_ex -- v1 := recFullP(...)
  obtain ⟨_, hft⟩ := hft_ex
  sep_step -- tblPtr := mem[hp + 2]
  sep_step -- tblLen := mem[hp + 3]
  wr_set tblLen := (encodeFolioTable entries).length
  have hentLen : entries.length ≤ gfNumRowsBound a d := by
    have h1 := isFolioTable_length_le hft
    exact le_trans h1 (allCanonicalRowSpecs_length_le_bound a d)
  have htblLen_le : tblLen ≤ folioTableEncConst a d * (G.size + 1) :=
    le_trans (encodeFolioTable_length_le_bound le_rfl hft) (folioTableEncBound_le_const a d G.size)
  wr_set outCapV := maxRowBufLen a d + tblLen
  wr_set scrSzV := tableLookupScratch a K
  have houtCap_le : outCapV + scrSzV ≤ remAfterRec := by
    have h1 : maxRowBufLen a d + folioTableEncConst a d + tableLookupScratch a K + 10 ≤ qC := by
      dsimp only [qC, rmQueryLinConst, K]; wr_omega
    have hmul := Nat.mul_le_mul_right (Ntot + 1) h1
    have h2 : maxRowBufLen a d ≤ maxRowBufLen a d * (Ntot + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h3 : tableLookupScratch a K ≤ tableLookupScratch a K * (Ntot + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h4 : 10 ≤ 10 * (Ntot + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h5 : tblLen ≤ folioTableEncConst a d * (Ntot + 1) :=
      le_trans htblLen_le (Nat.mul_le_mul_left _ (by dsimp only [Ntot]; wr_omega))
    have hdist : (maxRowBufLen a d + folioTableEncConst a d + tableLookupScratch a K + 10) * (Ntot + 1) =
        maxRowBufLen a d * (Ntot + 1) + folioTableEncConst a d * (Ntot + 1) +
        tableLookupScratch a K * (Ntot + 1) + 10 * (Ntot + 1) := by ring
    dsimp only [remAfterRec, outCapV, scrSzV]; wr_omega
  wr_set remEnd := remAfterRec - (outCapV + scrSzV)
  have hremEnd_eq : remAfterRec + r = outCapV + (scrSzV + (remEnd + r)) := by
    dsimp only [remEnd]; wr_omega
  sep_apply (congrArg (Assn.free v1) hremEnd_eq)
  sep_apply free_split_rq v1 outCapV _
  sep_apply free_split_rq (v1 + outCapV) scrSzV _
  sep_apply (show Assn.free v1 outCapV ≤ Assn.block v1 outCapV from Assn.list_le_block (List.length_replicate))
  sep_apply (show Assn.free (v1 + outCapV) scrSzV ≤ Assn.block (v1 + outCapV) scrSzV from Assn.list_le_block (List.length_replicate))
  have hent_scan : ∀ e ∈ entries, e.1.IsValid a ∧ e.1.detail ≤ d ∧
      e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
      e.2.joinEdges.length = e.1.graph.m ∧
      maxRowBufLen a d + e.2.encode.length ≤ outCapV ∧
      e.2.encode.length ≤ tblLen := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hft.1 e he
    have heLen : e.2.encode.length ≤ tblLen := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hsp := folioTable_split_rq entries hj
      have hlen : (encodeFolioTable entries).length =
          (entries.length :: (entries.take j).flatMap fun p => p.1.encode ++ p.2.encode).length +
          (entries[j]'hj).1.encode.length + (entries[j]'hj).2.encode.length +
          ((entries.drop (j + 1)).flatMap fun p => p.1.encode ++ p.2.encode).length := by
        rw [hsp, List.length_append, List.length_append, List.length_append]; wr_omega
      dsimp only [tblLen]; wr_omega
    exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, by dsimp only [outCapV]; wr_omega, heLen⟩
  have hentCntW : entries.length + 2 < 2 ^ w := by
    have h1 : entries.length ≤ tblLen := by
      have haux : ∀ es : List (ConcreteRow × RowWitness),
          es.length ≤ (es.flatMap fun p => p.1.encode ++ p.2.encode).length := fun es => by
        induction es with
        | nil => simp
        | cons e t ih =>
          have hp := e.1.encode_length_pos
          rw [List.flatMap_cons, List.length_append, List.length_append, List.length_cons]; wr_omega
      have := haux entries
      dsimp only [tblLen, encodeFolioTable]; rw [List.length_cons]; wr_omega
    have hv1' : v1 ≤ hp + 2 + tF := hv1_le
    wr_omega
  have hvEnd_le_bud : v1 + outCapV + scrSzV ≤ hp + bud := by
    have hv1' : v1 ≤ hp + 2 + tF := hv1_le
    dsimp only [remAfterRec] at houtCap_le ⊢; wr_omega
  have hvEndW : v1 + outCapV + scrSzV < 2 ^ w := by wr_omega
  sep_step from (⟨a, d, allowed, entries, v1, hp⟩ : RmQueryRunScanArgs)
    with hvEnd_eq hw_le_out hscan_res -- vEnd := runScanP(...)
  subst vEnd
  sep_apply rmQuery_pre_blk rfl htbl_lo htbl_hi
  sep_apply (show Assn.free (v1 + outCapV + scrSzV) (remEnd + r) =
      Assn.free (v1 + outCapV + scrSzV) r * Assn.free (v1 + outCapV + scrSzV + r) remEnd by
    rw [Nat.add_comm remEnd r, free_split_rq])
  sep_apply (show Assn.free (v1 + outCapV + scrSzV + r) remEnd ≤ Assn.gc from (Assn.noDebt_list _ _).le_gc)
  have hqRes : RootedQueryResult G X hX_nd allowed res := queryResult_of_scan hft hAl hscan_res
  have hv1_ge_hp2 : hp + 2 ≤ v1 := by wr_omega
  have hv1_w_le : v1 + (rootedQueryWords res).length ≤ v1 + outCapV + scrSzV := by wr_omega
  have hcr_ok : (tF : ℤ) + (rmQueryScanCost a d allowed.length tblLen : ℤ) + 200 ≤ (bud : ℤ) :=
    rmQuery_cr_ok (alLen := alLen)
      (le_trans (Nat.le_of_lt (encodeConcreteRows_length_ge allowed)) (by dsimp only [alLen]; wr_omega))
      htblLen_le (by dsimp only [bud, rmQueryBudget, Ntot, qC] at htF_le ⊢; wr_omega)
  clear hT_mono hrec hrunScan hft hent_scan hscan_res hAl hX_lt
  sep_step -- return vEnd
  · push_cast at hcr_ok ⊢; wr_linarith only [hcr_ok]
  · exact ⟨hX_nd, hqRes⟩

/-! ## Section 5: Deterministic linkable module `rmQueryMod` -/

/-- Deterministic linkable module for **Lemma 14.1, request (ii)** (`rootedQuerySpec`),
parameterized by the model-mode folio entry name `recFullName`. Expects `rm_rowIsoCheck`,
`rm_skipSrcEntry`, `rm_tableLookupHit`, and `copy` in scope. -/
def rmQueryMod (recFullName : String) : Module String := ⟨[
  ("rm_queryEmitHit", fun idx => rmQueryEmitHitProg
    (idx "rm_skipSrcEntry") (idx "copy") (idx "rm_tableLookupHit")),
  ("rm_queryCheckOneRowLoop", fun idx => rmQueryCheckOneRowLoopProg
    (idx "rm_rowIsoCheck") (idx "rm_skipSrcEntry") (idx "rm_queryEmitHit")),
  ("rm_queryCheckOneRow", fun idx => rmQueryCheckOneRowProg (idx "rm_queryCheckOneRowLoop")),
  ("rm_queryScan", fun idx => rmQueryScanProg (idx "rm_queryCheckOneRow") (idx "rm_skipSrcEntry")),
  ("rm_queryRunScan", fun idx => rmQueryRunScanProg (idx "rm_queryScan")),
  ("rm_queryMain", fun idx => rmQueryProg (idx recFullName) (idx "rm_queryRunScan"))
]⟩

theorem rmQueryMod_noRand (recFullName : String) : (rmQueryMod recFullName).NoRand := by
  unfold rmQueryMod; wram_no_rand

end MinorDecomp
