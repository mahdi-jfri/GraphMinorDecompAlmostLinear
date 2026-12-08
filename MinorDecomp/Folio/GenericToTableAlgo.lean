module

public import MinorDecomp.Folio.GenericToTableStep
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Conversion from `IsGenericFolioOutput` to `IsFolioTable` (`GenericToTableAlgo`)

Converts the flat witness output `out` of `[KPS, Lemma 8.1]` (`genericFolioSpec`)
into a deduplicated `encodeFolioTable entries` satisfying `IsFolioTable G X hX_nd d entries`
in linear time `O_{a,d}(G.size + out.length + 1)`:
1. `genericToTableLoopProg`: loops over the `numChunks` witness chunks with precomputed buffer pointers.
2. `genericToTableProg`: splits scratch, runs `genericToTableInitProg`, runs `genericToTableLoopProg`.
3. `genericToTableMod`: deterministic linkable `Module String`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Scratch size needed by `genericToTableProg a d gn`. -/
def genericToTableScratch (a d gn : ℕ) : ℕ :=
  let K := a + d
  gn + gn + (2 + 2 * K * K + 1 + 2 * K + a) + (1 + 2 * K + a) + 1 + rowIsoScratch a K + K

/-- Output buffer capacity for `genericToTableProg`. -/
def genericToTableOutCap (a d outLen : ℕ) : ℕ :=
  let K := a + d
  1 + (allCanonicalRowSpecs a d).length * (2 + 2 * K * K + 1 + 2 * K + a) + outLen

def genericToTableCost (a d gn outLen : ℕ) : ℕ :=
  let K := a + d
  let numC := (allCanonicalRowSpecs a d).length
  let perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  let rowCap := 2 + 2 * K * K + 1 + 2 * K + a
  20 * gn + 60 * a + 260 * outLen +
    numC * (numC * perSrc + 3 * rmSkipEncListsCost K + 115 * (K * K) + 40 * rowCap + 600) + 400

private lemma genericToTableCost_eq (a d gn outLen : ℕ) :
    genericToTableCost a d gn outLen =
      20 * gn + 60 * a + 260 * outLen + (allCanonicalRowSpecs a d).length * genericToTablePerChunk a d + 400 := rfl

private lemma genericToTableScratch_split (a d gn scratch : ℕ) :
    let K := a + d
    let rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
    let lblCap := 1 + 2 * K + a
    Assn.block scratch (genericToTableScratch a d gn) =
      Assn.block scratch gn *
      Assn.block (scratch + gn) gn *
      Assn.block (scratch + gn + gn) rowBufLen *
      Assn.block (scratch + gn + gn + rowBufLen) lblCap *
      Assn.block (scratch + gn + gn + rowBufLen + lblCap) 1 *
      Assn.block (scratch + gn + gn + rowBufLen + lblCap + 1) (rowIsoScratch a K) *
      Assn.block (scratch + gn + gn + rowBufLen + lblCap + 1 + rowIsoScratch a K) K := by
  unfold genericToTableScratch
  dsimp only
  rw [Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc, mul_assoc]

/-! ## Pure bridge lemmas -/

private lemma genericToTable_extract_raw {G : Graph} {X : List ℕ} {d : ℕ} {out : List ℕ}
    (hX_nd : X.Nodup) (hgen : IsGenericFolioOutput G X.toFinset d out) :
    let a := X.length
    let K := a + d
    ∃ raw : List (ConcreteRow × RowWitness),
      raw.length = (allCanonicalRowSpecs a d).length ∧
      out = (raw.flatMap fun p => p.2.encode) ∧
      (∀ i (hi : i < raw.length),
        (raw[i]'hi).1 = reconstructRowFromWitness G X (raw[i]'hi).2.branches (raw[i]'hi).2.joinEdges ∧
        (raw[i]'hi).1.IsValid a ∧ (raw[i]'hi).1.graph.n ≤ K ∧ (raw[i]'hi).1.graph.m ≤ K * K ∧
        (raw[i]'hi).2.IsValid G X (raw[i]'hi).1) ∧
      (∀ p ∈ raw, p.1.IsValid a) ∧
      (∀ p ∈ raw, p.1.encode.length ≤ 2 + 2 * K * K + 1 + 2 * K + a) ∧
      (∀ p ∈ raw, (encLists (p.2.branches.map (chunkBranchLabel X))).length ≤ 1 + 2 * K + a) := by
  dsimp only
  wr_set a := X.length
  wr_set K := a + d
  have hcard : X.toFinset.card = a := List.toFinset_card_of_nodup hX_nd
  have hnumC_eq : (allCanonicalRowSpecs X.toFinset.card d).length = (allCanonicalRowSpecs a d).length := by
    rw [hcard]
  obtain ⟨names, hbij, hinj, chunks, hclen, hchunks, hout_flat⟩ := hgen
  have hrecon_ex : ∀ i : Fin (allCanonicalRowSpecs a d).length,
      ∃ p : ConcreteRow × RowWitness,
        chunks.getD i.1 [] = p.2.encode ∧
        p.1 = reconstructRowFromWitness G X p.2.branches p.2.joinEdges ∧
        p.1.IsValid a ∧ p.1.graph.n ≤ K ∧ p.1.graph.m ≤ K * K ∧
        p.2.IsValid G X p.1 := by
    intro i
    let i' : Fin (allCanonicalRowSpecs X.toFinset.card d).length := ⟨i.1, by wr_omega⟩
    obtain ⟨W, R, hR, hW_enc, hR_def, hRn, hRed, _, hW_val, _⟩ :=
      reconstructRow_of_encodedRowTreeModel hX_nd hbij hinj (hchunks i')
    wr_set spec := (allCanonicalRowSpecs X.toFinset.card d)[i']
    have hrN_le : R.graph.n ≤ K := by rw [hRn]; have := spec.rN_le; wr_omega
    have hrM_le : R.graph.m ≤ K * K := by
      have hcard_e : spec.rEdges.length = spec.rEdges.toFinset.card :=
        (List.toFinset_card_of_nodup spec.rEdges_nd).symm
      have hsub : spec.rEdges.toFinset ⊆ Finset.range spec.rN ×ˢ Finset.range spec.rN := fun p hp => by
        have hlt := spec.rEdges_lt p (List.mem_toFinset.mp hp)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_trans hlt.1 hlt.2), Finset.mem_range.mpr hlt.2⟩
      have hle1 : spec.rEdges.length ≤ spec.rN * spec.rN := by
        rw [hcard_e]; exact le_trans (Finset.card_le_card hsub) (by simp)
      have hle2 : spec.rN ≤ K := by have := spec.rN_le; wr_omega
      have hrm : R.graph.m = spec.rEdges.length := by simp [Graph.m, hRed]
      rw [hrm]; exact le_trans hle1 (Nat.mul_le_mul hle2 hle2)
    exact ⟨(R, W), hW_enc, hR_def, hR, hrN_le, hrM_le, hW_val⟩
  let raw : List (ConcreteRow × RowWitness) :=
    List.ofFn fun i : Fin (allCanonicalRowSpecs a d).length => Classical.choose (hrecon_ex i)
  have hraw_len : raw.length = (allCanonicalRowSpecs a d).length := List.length_ofFn
  have hraw_spec : ∀ i (hi : i < raw.length),
      chunks.getD i [] = (raw[i]'hi).2.encode ∧
      (raw[i]'hi).1 = reconstructRowFromWitness G X (raw[i]'hi).2.branches (raw[i]'hi).2.joinEdges ∧
      (raw[i]'hi).1.IsValid a ∧ (raw[i]'hi).1.graph.n ≤ K ∧ (raw[i]'hi).1.graph.m ≤ K * K ∧
      (raw[i]'hi).2.IsValid G X (raw[i]'hi).1 := by
    intro i hi
    have hi' : i < (allCanonicalRowSpecs a d).length := by wr_omega
    have hget : raw[i]'hi = Classical.choose (hrecon_ex ⟨i, hi'⟩) := by simp [raw]
    rw [hget]; exact Classical.choose_spec (hrecon_ex ⟨i, hi'⟩)
  have hout_eq_raw : out = raw.flatMap fun p => p.2.encode := by
    rw [hout_flat, List.flatten_eq_flatMap]
    have hch_eq : chunks = raw.map fun p => p.2.encode := by
      apply List.ext_getElem (by simp [hraw_len]; wr_omega)
      intro i hi1 hi2
      have hi_r : i < raw.length := by simpa using hi2
      rw [List.getElem_map, ← List.getD_eq_getElem _ [] hi1]
      exact (hraw_spec i hi_r).1
    rw [hch_eq, List.flatMap_map]; rfl
  refine ⟨raw, hraw_len, hout_eq_raw, fun i hi => (hraw_spec i hi).2, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact (hraw_spec i hi).2.2.1
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, _, hR, hRN, hRM, _⟩ := hraw_spec i hi
    have hl := encLists_lbls_len_le hR
    have hlen : (raw[i]'hi).1.encode.length = 2 + 2 * (raw[i]'hi).1.graph.m + (encLists (raw[i]'hi).1.labels).length := by
      simp [ConcreteRow.encode, Graph.encode, encPairs, Graph.m]; wr_omega
    have h2eq : 2 * K * K = 2 * (K * K) := by ring
    wr_omega
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, hR_def, hR, hRN, _, _⟩ := hraw_spec i hi
    have hl := encLists_lbls_len_le hR
    have heq : (raw[i]'hi).1.labels = (raw[i]'hi).2.branches.map (chunkBranchLabel X) := by
      rw [hR_def]; rfl
    rw [heq] at hl; wr_omega

private lemma genericToTable_prove_ft {G : Graph} {X : List ℕ} {d : ℕ} {out : List ℕ}
    {raw : List (ConcreteRow × RowWitness)}
    (hX_nd : X.Nodup) (hgen : IsGenericFolioOutput G X.toFinset d out)
    (hraw_len : raw.length = (allCanonicalRowSpecs X.length d).length)
    (hout_eq_raw : out = raw.flatMap fun p => p.2.encode)
    (hraw_recon : ∀ i (hi : i < raw.length),
      (raw[i]'hi).1 = reconstructRowFromWitness G X (raw[i]'hi).2.branches (raw[i]'hi).2.joinEdges)
    (hraw_val : ∀ p ∈ raw, p.1.IsValid X.length) :
    IsFolioTable G X hX_nd d (genericDedupStep X.length raw raw.length) := by
  have hcard : X.toFinset.card = X.length := List.toFinset_card_of_nodup hX_nd
  have hnumC_eq : (allCanonicalRowSpecs X.toFinset.card d).length = (allCanonicalRowSpecs X.length d).length := by
    rw [hcard]
  obtain ⟨hent_sub, hent_nd, hent_cov, _⟩ := genericDedupStep_props hraw_val le_rfl
  refine isFolioTable_of_genericDedup hX_nd hgen (raw := raw)
    (entries := genericDedupStep X.length raw raw.length) ?_
    (fun e he => by simpa [List.take_length] using hent_sub e he)
    hent_nd
    (fun r hr => hent_cov r (by simpa [List.take_length] using hr))
  intro names' hbij' hinj' chunks' hclen' hchunks' hout'
  have hlen_eq : raw.length = chunks'.length := by wr_omega
  refine ⟨hlen_eq, fun i hi => ?_⟩
  have hex' : ∀ k : Fin chunks'.length, ∃ W' : RowWitness, chunks'.getD k.1 [] = W'.encode := fun k => by
    obtain ⟨W', _, _, hW'enc, _⟩ :=
      reconstructRow_of_encodedRowTreeModel hX_nd hbij' hinj' (hchunks' ⟨k.1, by wr_omega⟩)
    exact ⟨W', hW'enc⟩
  let ws' : List RowWitness := List.ofFn fun k : Fin chunks'.length => Classical.choose (hex' k)
  have hws'_len : ws'.length = chunks'.length := List.length_ofFn
  have hws'_flat : (ws'.map RowWitness.encode).flatten = out := by
    rw [hout']; congr 1
    apply List.ext_getElem (by simp [hws'_len])
    intro k hk1 hk2
    have hk_c : k < chunks'.length := hk2
    rw [List.getElem_map, ← List.getD_eq_getElem _ [] hk_c]
    have hget : ws'[k]'(by wr_omega) = Classical.choose (hex' ⟨k, hk_c⟩) := by simp only [ws', List.getElem_ofFn]
    rw [hget]; exact (Classical.choose_spec (hex' ⟨k, hk_c⟩)).symm
  have hraw_flat : ((raw.map Prod.snd).map RowWitness.encode).flatten = out := by
    rw [hout_eq_raw, List.flatten_eq_flatMap, List.map_map, List.flatMap_map]; rfl
  have huniq := witnessChunks_unique (ws₁ := raw.map Prod.snd) (ws₂ := ws')
    (by simp [hws'_len, hlen_eq]) (hraw_flat.trans hws'_flat.symm) i (by simp [hlen_eq, hi])
  have hget_c : chunks'.getD i [] = (ws'[i]'(by wr_omega)).encode := by
    have hget : ws'[i]'(by wr_omega) = Classical.choose (hex' ⟨i, hi⟩) := by simp only [ws', List.getElem_ofFn]
    rw [hget]; exact Classical.choose_spec (hex' ⟨i, hi⟩)
  have h1_u : raw[i].2.encode = (ws'[i]'(by wr_omega)).encode := by simpa using huniq
  exact ⟨h1_u.trans hget_c.symm, hraw_recon i (by wr_omega)⟩

private lemma genericToTable_wk_je {G : Graph} {X : List ℕ} {Rk : ConcreteRow} {Wk : RowWitness}
    (hRk_val : Rk.IsValid X.length) (hWk_val : Wk.IsValid G X Rk) :
    ∀ eid ∈ Wk.joinEdges, eid < G.m ∧
      (∃ u₁ < Wk.branches.length, (G.edges.getD eid (0, 0)).1 ∈ Wk.branches.getD u₁ []) ∧
      (∃ u₂ < Wk.branches.length, (G.edges.getD eid (0, 0)).2 ∈ Wk.branches.getD u₂ []) := by
  intro eid heid
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heid
  have hj' : j < Rk.graph.m := by rw [← hWk_val.2.2.1]; exact hj
  obtain ⟨hgm, x, hx, y, hy, hjoin⟩ := hWk_val.2.2.2.2.2 ⟨j, hj'⟩
  have hget : Wk.joinEdges.getD j 0 = Wk.joinEdges[j]'hj := List.getD_eq_getElem _ _ hj
  have hgm' : Wk.joinEdges[j]'hj < G.m := hget ▸ hgm
  have hjoin' : Joins (G.edges.getD (Wk.joinEdges[j]'hj) (0, 0)) x y := by
    have : G.edges.getD (Wk.joinEdges.getD j 0) (0, 0) = G.edge ⟨Wk.joinEdges.getD j 0, hgm⟩ :=
      List.getD_eq_getElem _ _ hgm
    rw [← hget, this]; exact hjoin
  have hlt_e := hRk_val.1.1 (Rk.graph.edge ⟨j, hj'⟩) (List.getElem_mem hj')
  refine ⟨hgm', ?_, ?_⟩
  · rcases hjoin' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨(Rk.graph.edge ⟨j, hj'⟩).1, by rw [hWk_val.1]; exact hlt_e.1, h1.symm ▸ List.mem_toFinset.mp hx⟩
    · exact ⟨(Rk.graph.edge ⟨j, hj'⟩).2, by rw [hWk_val.1]; exact hlt_e.2, h1.symm ▸ List.mem_toFinset.mp hy⟩
  · rcases hjoin' with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ⟨(Rk.graph.edge ⟨j, hj'⟩).2, by rw [hWk_val.1]; exact hlt_e.2, h2.symm ▸ List.mem_toFinset.mp hy⟩
    · exact ⟨(Rk.graph.edge ⟨j, hj'⟩).1, by rw [hWk_val.1]; exact hlt_e.1, h2.symm ▸ List.mem_toFinset.mp hx⟩

private lemma genericToTable_chunk_cost_le {a d : ℕ} {X : List ℕ} {Rk : ConcreteRow} {Wk : RowWitness}
    {acc : List (ConcreteRow × RowWitness)}
    (ha : a = X.length)
    (hRkN : Rk.graph.n ≤ a + d) (hRkM : Rk.graph.m ≤ (a + d) * (a + d))
    (hWk_tr : Wk.branchTrees.length = Rk.graph.n) (hWk_je : Wk.joinEdges.length = Rk.graph.m)
    (hRk_enc : Rk.encode.length ≤ 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a)
    (hWk_lbl : (encLists (Wk.branches.map (chunkBranchLabel X))).length ≤ 1 + 2 * (a + d) + a)
    (hentN : ∀ e ∈ acc, e.1.graph.n ≤ a + d) (hentM : ∀ e ∈ acc, e.1.graph.m ≤ (a + d) * (a + d))
    (hcnt : acc.length ≤ (allCanonicalRowSpecs a d).length) :
    reconstructOneChunkCost X Wk + genericToTableDedupAppendCost a acc Rk Wk + 80 ≤
    260 * Wk.encode.length + genericToTablePerChunk a d := by
  wr_set K := a + d
  have hrecon_cost : reconstructOneChunkCost X Wk ≤
      140 * Wk.encode.length + rmSkipEncListsCost K + 90 * (K * K) + 18 * (1 + 2 * K + a) + 280 := by
    unfold reconstructOneChunkCost scanChunkBranchesCost emitChunkEdgesCost
    have hbr_le : (encLists Wk.branches).length ≤ Wk.encode.length := by simp [RowWitness.encode]
    have hsk_le : rmSkipEncListsCost Wk.branchTrees.length ≤ rmSkipEncListsCost K := by
      unfold rmSkipEncListsCost; rw [hWk_tr]; wr_omega
    have hje_le : Wk.joinEdges.length ≤ K * K := by rw [hWk_je]; exact hRkM
    wr_omega
  have hscan_cost := scanRowInSrcCost_le_gt hRkN hRkM hentN hentM hcnt
  unfold genericToTablePerChunk genericToTableDedupAppendCost genericToTableAppendCost
  dsimp only [K] at hrecon_cost hRk_enc hWk_lbl ⊢
  wr_omega

/-! ## Section 1: `genericToTableLoopProg` -/

wram_def genericToTableLoopProg (reconP dedupAppP : ℕ)
    (gPtr, a, numChunks, genPtr, tblOut, xIdxPtr, brOfPtr, rowBuf, lblTmp, endRowCell, isoScr, permBuf) {
  tblPos := tblOut + 1
  cnt := 0
  cPos := genPtr
  idx := 0
  while idx < numChunks {
    nextPos := reconP(gPtr, a, xIdxPtr, brOfPtr, cPos, rowBuf, lblTmp, endRowCell)
    rowEnd := mem[endRowCell]
    rowLen := rowEnd - rowBuf
    wLen := nextPos - cPos
    newTblPos := dedupAppP(a, rowBuf, rowLen, cPos, wLen, tblOut, tblPos, cnt, isoScr, permBuf)
    if tblPos < newTblPos {
      cnt := cnt + 1
    } else {
      skip
    }
    tblPos := newTblPos
    cPos := nextPos
    idx := idx + 1
  }
  return tblPos
}

def GenericToTableLoopPre (w : ℕ) (G : Graph) (X : List ℕ) (d : ℕ) (xIdx br0 : List ℕ)
    (raw : List (ConcreteRow × RowWitness))
    (gPtr genPtr tblOut xIdxPtr brOfPtr rowBuf lblTmp endRowCell isoScr permBuf : ℕ) : Prop :=
  let a := X.length
  let K := a + d
  let rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  let lblCap := 1 + 2 * K + a
  let out := raw.flatMap fun p => p.2.encode
  let outCap := genericToTableOutCap a d out.length
  G.IsValid ∧ xIdx.length = G.n ∧ br0.length = G.n ∧
  (∀ v < G.n, xIdx.getD v 0 = if v ∈ X then X.idxOf v else a) ∧
  raw.length = (allCanonicalRowSpecs a d).length ∧
  (∀ i (hi : i < raw.length),
    (raw[i]'hi).1 = reconstructRowFromWitness G X (raw[i]'hi).2.branches (raw[i]'hi).2.joinEdges ∧
    (raw[i]'hi).1.IsValid a ∧ (raw[i]'hi).1.graph.n ≤ K ∧ (raw[i]'hi).1.graph.m ≤ K * K ∧
    (raw[i]'hi).2.IsValid G X (raw[i]'hi).1) ∧
  (∀ p ∈ raw, p.1.IsValid a) ∧
  (∀ p ∈ raw, p.1.encode.length ≤ rowBufLen) ∧
  (∀ p ∈ raw, (encLists (p.2.branches.map (chunkBranchLabel X))).length ≤ lblCap) ∧
  gPtr + G.encode.length < 2 ^ w ∧
  genPtr + out.length < 2 ^ w ∧
  tblOut + outCap < 2 ^ w ∧
  xIdxPtr + G.n < 2 ^ w ∧ brOfPtr + G.n < 2 ^ w ∧
  rowBuf + rowBufLen < 2 ^ w ∧ lblTmp + lblCap < 2 ^ w ∧
  endRowCell + 1 < 2 ^ w ∧ isoScr + rowIsoScratch a K < 2 ^ w ∧ permBuf + K < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ out.length + 2 < 2 ^ w ∧ raw.length + 2 < 2 ^ w ∧
  rowBufLen + 2 < 2 ^ w ∧ 2 * K * K + 4 < 2 ^ w ∧ K + 2 < 2 ^ w

def genericToTableLoopSpec (w : ℕ) :
    Spec (Graph × List ℕ × ℕ × List ℕ × List ℕ × List (ConcreteRow × RowWitness)) where
  pre := fun (G, X, d, xIdx, br0, raw) args =>
    ⨆ (gPtr : ℕ) (genPtr : ℕ) (tblOut : ℕ) (xIdxPtr : ℕ) (brOfPtr : ℕ)
      (rowBuf : ℕ) (lblTmp : ℕ) (endRowCell : ℕ) (isoScr : ℕ) (permBuf : ℕ),
    let a := X.length
    let K := a + d
    let rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
    let lblCap := 1 + 2 * K + a
    let out := raw.flatMap fun p => p.2.encode
    let outCap := genericToTableOutCap a d out.length
    ⌜args = [gPtr, a, (allCanonicalRowSpecs a d).length, genPtr, tblOut, xIdxPtr, brOfPtr, rowBuf, lblTmp, endRowCell, isoScr, permBuf] ∧
      GenericToTableLoopPre w G X d xIdx br0 raw gPtr genPtr tblOut xIdxPtr brOfPtr rowBuf lblTmp endRowCell isoScr permBuf⌝ *
    Assn.list gPtr G.encode *
    Assn.list genPtr out *
    Assn.list tblOut (encodeFolioTable []) *
    Assn.block (tblOut + 1) (outCap - 1) *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr br0 *
    Assn.block rowBuf rowBufLen *
    Assn.block lblTmp lblCap *
    Assn.block endRowCell 1 *
    Assn.block isoScr (rowIsoScratch a K) *
    Assn.block permBuf K
  post := fun (G, X, d, xIdx, _br0, raw) args endPtr =>
    ⨆ (gPtr : ℕ) (genPtr : ℕ) (tblOut : ℕ) (xIdxPtr : ℕ) (brOfPtr : ℕ)
      (rowBuf : ℕ) (lblTmp : ℕ) (endRowCell : ℕ) (isoScr : ℕ) (permBuf : ℕ) (brEnd : List ℕ),
    let a := X.length
    let K := a + d
    let rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
    let lblCap := 1 + 2 * K + a
    let out := raw.flatMap fun p => p.2.encode
    let outCap := genericToTableOutCap a d out.length
    let entries := genericDedupStep a raw raw.length
    ⌜args = [gPtr, a, (allCanonicalRowSpecs a d).length, genPtr, tblOut, xIdxPtr, brOfPtr, rowBuf, lblTmp, endRowCell, isoScr, permBuf] ∧
      brEnd.length = G.n ∧
      endPtr = tblOut + (encodeFolioTable entries).length ∧
      (encodeFolioTable entries).length ≤ outCap⌝ *
    Assn.list gPtr G.encode *
    Assn.list genPtr out *
    Assn.list tblOut (encodeFolioTable entries) *
    Assn.block (tblOut + (encodeFolioTable entries).length) (outCap - (encodeFolioTable entries).length) *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr brEnd *
    Assn.block rowBuf rowBufLen *
    Assn.block lblTmp lblCap *
    Assn.block endRowCell 1 *
    Assn.block isoScr (rowIsoScratch a K) *
    Assn.block permBuf K

def genericToTableLoopCost (a d outLen numC : ℕ) : ℕ :=
  260 * outLen + numC * genericToTablePerChunk a d + 80

theorem genericToTableLoop_meets {w : ℕ} {prog : Program} {f reconP dedupAppP : ℕ}
    (hp : prog.procs[f]? = some (genericToTableLoopProg reconP dedupAppP))
    (hrecon : Meets w prog reconP ((reconstructOneChunkSpec w).withCost fun x _ =>
      reconstructOneChunkCost x.2.1 x.2.2.2.2.1))
    (hdedup : Meets w prog dedupAppP ((genericToTableDedupAppendSpec w).withCost fun x _ =>
      genericToTableDedupAppendCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)) :
    Meets w prog f ((genericToTableLoopSpec w).withCost fun x _ =>
      genericToTableLoopCost x.2.1.length x.2.2.1 (x.2.2.2.2.2.flatMap fun p => p.2.encode).length x.2.2.2.2.2.length) := by
  sep_enter ⟨G, X, d, xIdx, br0, raw⟩ with hpre
  rcases hpre with ⟨hG, hxLen, hbr0Len, hxSpec, hraw_len, hraw_spec, hraw_val, hraw_row_le, hraw_lbl_le,
    hgW, hgenW, htblW, hxW, hbrW, hrbW, hlblW, heW, hisoW, hpermW, h2mW, houtW, hnumCW, hrbl2W, h2K2W, hKW⟩
  wr_set a := X.length
  wr_set K := a + d
  wr_set rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  wr_set lblCap := 1 + 2 * K + a
  wr_set out := raw.flatMap fun p => p.2.encode
  wr_set outCap := genericToTableOutCap a d out.length
  have hw1 : 1 < 2 ^ w := by wr_omega
  have h2KK_eq : 2 * K * K = 2 * (K * K) := by ring
  have houtCap_pos : 1 ≤ outCap := by unfold outCap genericToTableOutCap; dsimp only; wr_omega
  sep_step -- tblPos := tblOut + 1
  sep_step -- cnt := 0
  sep_step -- cPos := genPtr
  sep_step -- idx := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ConcreteRow × RowWitness)) =>
      let idx := st.1; let nextPos_ := st.2.1; let rowEnd_ := st.2.2.1; let rowLen_ := st.2.2.2.1
      let wLen_ := st.2.2.2.2.1; let newTblPos_ := st.2.2.2.2.2.1
      let brCur := st.2.2.2.2.2.2.1; let acc := st.2.2.2.2.2.2.2
      let cOff := ((raw.take idx).flatMap fun p => p.2.encode).length
      ⟨[gPtr, a, (allCanonicalRowSpecs a d).length, genPtr, tblOut, xIdxPtr, brOfPtr, rowBuf, lblTmp, endRowCell, isoScr, permBuf,
        tblOut + (encodeFolioTable acc).length, acc.length, genPtr + cOff, idx,
        nextPos_, rowEnd_, rowLen_, wLen_, newTblPos_],
       idx ≤ raw.length ∧ brCur.length = G.n ∧ acc = genericDedupStep a raw idx,
       260 * (out.length - cOff) + (raw.length - idx) * genericToTablePerChunk a d + 40,
       [Assn.list gPtr G.encode, Assn.list genPtr out,
        Assn.list tblOut (encodeFolioTable acc),
        Assn.block (tblOut + (encodeFolioTable acc).length) (outCap - (encodeFolioTable acc).length),
        Assn.list xIdxPtr xIdx, Assn.list brOfPtr brCur,
        Assn.block rowBuf rowBufLen, Assn.block lblTmp lblCap,
        Assn.block endRowCell 1, Assn.block isoScr (rowIsoScratch a K), Assn.block permBuf K]⟩)
    (fun st => raw.length - st.1)
    from (0, 0, 0, 0, 0, 0, br0, [])
    with ⟨idx, nextPos_, rowEnd_, rowLen_, wLen_, newTblPos_, brCur, acc⟩
  · have hidx_lt : idx < raw.length := by wr_omega
    have hacc_def : genericDedupStep a raw idx = acc := hinv_2.symm
    wr_set rwk := raw[idx]'hidx_lt
    wr_set Rk := rwk.1
    wr_set Wk := rwk.2
    obtain ⟨hRk_def, hRk_val, hRkN_le, hRkM_le, hWk_val⟩ := hraw_spec idx hidx_lt
    obtain ⟨hacc_sub, _, _, hacc_len_le⟩ := hacc_def ▸ genericDedupStep_props hraw_val (by wr_omega : idx ≤ raw.length)
    wr_set cPre := (raw.take idx).flatMap fun p => p.2.encode
    wr_set cSuf := (raw.drop (idx + 1)).flatMap fun p => p.2.encode
    have hout_sp : out = cPre ++ Wk.encode ++ cSuf := by
      have hsp : raw = raw.take idx ++ rwk :: raw.drop (idx + 1) := by
        conv_lhs => rw [← List.take_append_drop idx raw]
        congr 1; exact List.drop_eq_getElem_cons hidx_lt
      change raw.flatMap (fun p => p.2.encode) = _
      conv_lhs => rw [hsp]
      simp [cPre, cSuf, Wk, List.flatMap_append, List.append_assoc]
    have hout_len_sp : out.length = cPre.length + Wk.encode.length + cSuf.length := by
      rw [hout_sp, List.length_append, List.length_append]
    have hcPre_next : ((raw.take (idx + 1)).flatMap fun p => p.2.encode).length = cPre.length + Wk.encode.length := by
      rw [List.take_succ_eq_append_getElem hidx_lt, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hout_rejoin : Assn.list genPtr cPre *
        Assn.list (genPtr + cPre.length) Wk.encode *
        Assn.list (genPtr + cPre.length + Wk.encode.length) cSuf =
        Assn.list genPtr out := by
      rw [hout_sp, Assn.list_append, Assn.list_append, List.length_append, ← Nat.add_assoc]
    have hWk_br_lt : ∀ u < Wk.branches.length, ∀ v ∈ Wk.branches.getD u [], v < G.n := fun u hu v hv =>
      (hWk_val.2.2.2.1 u (by rw [← hWk_val.1]; exact hu)).2.1 v (List.mem_toFinset.mpr hv)
    have hWk_disj : ∀ u < Wk.branches.length, ∀ u' < Wk.branches.length, u ≠ u' →
        Disjoint (Wk.branches.getD u []).toFinset (Wk.branches.getD u' []).toFinset := fun u hu u' hu' hne =>
      hWk_val.2.2.2.2.1 u (by rw [← hWk_val.1]; exact hu) u' (by rw [← hWk_val.1]; exact hu') hne
    have hWk_je := genericToTable_wk_je hRk_val hWk_val
    have hRk_enc_le : Rk.encode.length ≤ rowBufLen := hraw_row_le rwk (List.getElem_mem hidx_lt)
    have hWk_lbl_le : (encLists (Wk.branches.map (chunkBranchLabel X))).length ≤ lblCap :=
      hraw_lbl_le rwk (List.getElem_mem hidx_lt)
    have hWk_trW : Wk.branchTrees.length + 2 < 2 ^ w := by rw [hWk_val.2.1]; wr_omega
    have hWk_2jW : 2 * Wk.joinEdges.length + 4 < 2 ^ w := by rw [hWk_val.2.2.1]; wr_omega
    have hRecon_enc_le : (reconstructRowFromWitness G X Wk.branches Wk.joinEdges).encode.length ≤ rowBufLen := by
      rw [← hRk_def]; exact hRk_enc_le
    have hcPos_WkW : genPtr + cPre.length + Wk.encode.length < 2 ^ w := by wr_omega
    have hWk_enc2W : Wk.encode.length + 2 < 2 ^ w := by wr_omega
    sep_apply hout_rejoin.symm
    sep_step from (G, X, xIdx, brCur, Wk, rowBufLen, lblCap) -- nextPos := reconP(...)
    sep_apply (show Assn.list rowBuf (reconstructRowFromWitness G X Wk.branches Wk.joinEdges).encode =
        Assn.list rowBuf Rk.encode by rw [← hRk_def])
    sep_apply (show Assn.block (rowBuf + (reconstructRowFromWitness G X Wk.branches Wk.joinEdges).encode.length)
        (rowBufLen - (reconstructRowFromWitness G X Wk.branches Wk.joinEdges).encode.length) =
        Assn.block (rowBuf + Rk.encode.length) (rowBufLen - Rk.encode.length) by rw [← hRk_def])
    sep_apply (show (endRowCell ↦ rowBuf + (reconstructRowFromWitness G X Wk.branches Wk.joinEdges).encode.length) =
        (endRowCell ↦ rowBuf + Rk.encode.length) by rw [← hRk_def])
    sep_step -- rowEnd := mem[endRowCell]
    sep_step -- rowLen := rowEnd - rowBuf
    sep_step -- wLen := nextPos - cPos
    have hsub_r : rowBuf + Rk.encode.length - rowBuf = Rk.encode.length := by wr_omega
    have hsub_w : genPtr + cPre.length + Wk.encode.length - (genPtr + cPre.length) = Wk.encode.length := by wr_omega
    have hacc_srcV : ∀ Rj ∈ rowSrcRows (.inr acc), Rj.IsValid a ∧ Rj.graph.n + 2 < 2 ^ w ∧ Rj.graph.m + 2 < 2 ^ w := by
      intro Rj hRj
      obtain ⟨e, he, rfl⟩ := (List.mem_map (l := acc) (f := Prod.fst)).mp hRj
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (hacc_sub e he))
      obtain ⟨_, hRjV, hRjN, hRjM, _⟩ := hraw_spec j hj
      exact ⟨hRjV, by wr_omega, by wr_omega⟩
    have hacc_srcW : ∀ e ∈ acc, e.2.branches.length = e.1.graph.n ∧
        e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (hacc_sub e he))
      obtain ⟨_, _, _, _, hW⟩ := hraw_spec j hj
      exact ⟨hW.1, hW.2.1, hW.2.2.1⟩
    have hacc1_cap : (encodeFolioTable (acc ++ [(Rk, Wk)])).length ≤ outCap := by
      have h1 := hacc_def ▸ genericDedupStep_encode_le (K := K) hraw_row_le (by wr_omega : idx ≤ raw.length)
      have henc_app : (encodeFolioTable (acc ++ [(Rk, Wk)])).length =
          (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length := by
        simp [encodeFolioTable, List.flatMap_append]; wr_omega
      have h2 : cPre.length + Wk.encode.length ≤ out.length := by wr_omega
      have h3 : (idx + 1) * rowBufLen ≤ raw.length * rowBufLen := Nat.mul_le_mul_right _ (by wr_omega)
      have h4 : (idx + 1) * rowBufLen = idx * rowBufLen + rowBufLen := Nat.succ_mul _ _
      unfold outCap genericToTableOutCap
      dsimp only [K, rowBufLen, cPre] at h1 h2 h3 h4 hRk_enc_le ⊢
      rw [← hraw_len]; wr_omega
    have hrowBuf_RkW : rowBuf + Rk.encode.length < 2 ^ w := by wr_omega
    have hRkN_W : Rk.graph.n + 2 < 2 ^ w := by dsimp only [Rk, rwk] at hRkN_le ⊢; wr_omega
    have hRkM_W : Rk.graph.m + 2 < 2 ^ w := by dsimp only [Rk, rwk] at hRkM_le ⊢; wr_omega
    have hRk_enc2W : Rk.encode.length + 2 < 2 ^ w := by wr_omega
    sep_step from (a, K, acc, Rk, Wk, outCap) -- newTblPos := dedupAppP(...)
    sep_apply hout_rejoin
    sep_apply (show (endRowCell ↦ rowBuf + Rk.encode.length) ≤ Assn.block endRowCell 1 by
      simpa using (Assn.list_le_block (a := endRowCell) (l := [rowBuf + Rk.encode.length]) (n := 1) rfl))
    sep_apply (show Assn.list rowBuf Rk.encode *
        Assn.block (rowBuf + Rk.encode.length) (rowBufLen - Rk.encode.length) ≤
        Assn.block rowBuf rowBufLen by
      calc _ ≤ Assn.block rowBuf Rk.encode.length *
                Assn.block (rowBuf + Rk.encode.length) (rowBufLen - Rk.encode.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
        _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' hRk_enc_le])
    have hper_ge : reconstructOneChunkCost X Wk + genericToTableDedupAppendCost a acc Rk Wk + 80 ≤
        260 * Wk.encode.length + genericToTablePerChunk a d :=
      genericToTable_chunk_cost_le rfl hRkN_le hRkM_le hWk_val.2.1 hWk_val.2.2.1
        hRk_enc_le hWk_lbl_le
        (fun e he => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (hacc_sub e he)); exact (hraw_spec j hj).2.2.1)
        (fun e he => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (hacc_sub e he)); exact (hraw_spec j hj).2.2.2.1)
        (by wr_omega)
    have hmulZ : ((raw.length : ℤ) - (idx : ℤ)) * (genericToTablePerChunk a d : ℤ) =
        (genericToTablePerChunk a d : ℤ) + ((raw.length : ℤ) - ((idx + 1 : ℕ) : ℤ)) * (genericToTablePerChunk a d : ℤ) := by
      push_cast; ring
    have hbr_next_len : (setAllBranchOwners Wk.branches Wk.branches.length brCur).length = G.n := by
      rw [setAllBranchOwners_length]; exact hinv_1
    wr_set accNext := if (acc.map Prod.fst).any (rowIsoCheck a Rk) then acc else acc ++ [(Rk, Wk)]
    have haccNext_eq : accNext = genericDedupStep a raw (idx + 1) := by
      unfold genericDedupStep
      rw [hacc_def, List.getD_eq_getElem _ _ hidx_lt]
    have hRk_pos : 0 < Rk.encode.length := by simp [ConcreteRow.encode, Graph.encode]
    have hnew_pos_eq : newTblPos = tblOut + (encodeFolioTable accNext).length := ‹newTblPos = _›
    have hlen_if : accNext.length = if (acc.map Prod.fst).any (rowIsoCheck a Rk) then acc.length else acc.length + 1 := by
      dsimp only [accNext]; split_ifs <;> simp
    have henc_if : (encodeFolioTable accNext).length =
        if (acc.map Prod.fst).any (rowIsoCheck a Rk) then (encodeFolioTable acc).length
        else (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length := by
      dsimp only [accNext]; split_ifs
      · rfl
      · simp [encodeFolioTable, List.flatMap_append]; wr_omega
    clear_value accNext
    sep_step -- if tblPos < newTblPos
    · have hcnt_next : acc.length + 1 = accNext.length := by
        cases h : (acc.map Prod.fst).any (rowIsoCheck a Rk)
        · simp [h] at hlen_if; wr_omega
        · simp [h] at henc_if; wr_omega
      sep_step -- cnt := cnt + 1
      sep_step -- tblPos := newTblPos
      sep_step -- cPos := nextPos
      sep_step -- idx := idx + 1
    · have hcnt_next : acc.length = accNext.length := by
        cases h : (acc.map Prod.fst).any (rowIsoCheck a Rk)
        · simp [h] at henc_if; wr_omega
        · simp [h] at hlen_if; wr_omega
      sep_step -- skip
      sep_step -- tblPos := newTblPos
      sep_step -- cPos := nextPos
      sep_step -- idx := idx + 1
  · have hidx_eq : idx = raw.length := by wr_omega
    subst hidx_eq
    have hentries_eq : acc = genericDedupStep a raw raw.length := hinv_2
    subst hentries_eq
    have hent_enc_le : (encodeFolioTable (genericDedupStep a raw raw.length)).length ≤ outCap := by
      have h1 := genericDedupStep_encode_le (K := K) hraw_row_le le_rfl
      have h2 : ((raw.take raw.length).flatMap fun p => p.2.encode).length = out.length := by
        rw [List.take_length]
      unfold outCap genericToTableOutCap; dsimp only [K, rowBufLen] at h1 ⊢; rw [← hraw_len]; wr_omega
    sep_step -- return tblPos
    dsimp only [out]; rw [List.take_length]; wr_omega
  · unfold genericToTableLoopCost
    dsimp only [out, a]
    simp only [encodeFolioTable, List.take_zero, List.flatMap_nil, List.length_nil, List.length_singleton,
      Nat.cast_zero, sub_zero]
    push_cast
    sep_entail

/-! ## Section 2: `genericToTableProg` -/

/-- Converts `out` (`numChunks = (allCanonicalRowSpecs a d).length` witness chunks at `genPtr`)
into a deduplicated `encodeFolioTable entries` at `tblOut`, returning the end pointer. -/
wram_def genericToTableProg (initP loopP : ℕ)
    (gPtr, a, xPtr, d, numChunks, genPtr, tblOut, scratch) {
  gn := mem[gPtr]
  K := a + d
  K2 := K * K
  rowBufLen := 2 + K2 + K2 + 1 + K + K + a
  lblCap := 1 + K + K + a
  xIdxPtr := scratch
  brOfPtr := xIdxPtr + gn
  rowBuf := brOfPtr + gn
  lblTmp := rowBuf + rowBufLen
  endRowCell := lblTmp + lblCap
  isoScr := endRowCell + 1
  permBuf := isoScr + K2 + K2 + a + a
  x := initP(a, gn, xPtr, tblOut, xIdxPtr)
  endPtr := loopP(gPtr, a, numChunks, genPtr, tblOut, xIdxPtr, brOfPtr, rowBuf, lblTmp, endRowCell, isoScr, permBuf)
  return endPtr
}

def genericToTableSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × List ℕ) where
  pre := fun (G, X, d, out) args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (genPtr : ℕ) (tblOut : ℕ) (scratch : ℕ),
    ⌜args = [gPtr, X.length, xPtr, d, (allCanonicalRowSpecs X.length d).length, genPtr, tblOut, scratch] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      IsGenericFolioOutput G X.toFinset d out ∧
      gPtr + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      genPtr + out.length < 2 ^ w ∧
      tblOut + genericToTableOutCap X.length d out.length < 2 ^ w ∧
      scratch + genericToTableScratch X.length d G.n < 2 ^ w ∧
      2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
      out.length + 2 < 2 ^ w ∧
      (allCanonicalRowSpecs X.length d).length + 2 < 2 ^ w ∧
      2 * (X.length + d) * (X.length + d) + 4 < 2 ^ w ∧
      X.length + d + 2 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list genPtr out *
    Assn.block tblOut (genericToTableOutCap X.length d out.length) *
    Assn.block scratch (genericToTableScratch X.length d G.n)
  post := fun (G, X, d, out) args endPtr =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (genPtr : ℕ) (tblOut : ℕ) (scratch : ℕ)
      (entries : List (ConcreteRow × RowWitness)),
    ⌜args = [gPtr, X.length, xPtr, d, (allCanonicalRowSpecs X.length d).length, genPtr, tblOut, scratch] ∧
      endPtr = tblOut + (encodeFolioTable entries).length ∧
      (encodeFolioTable entries).length ≤ genericToTableOutCap X.length d out.length ∧
      ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list genPtr out *
    Assn.list tblOut (encodeFolioTable entries) *
    Assn.block (tblOut + (encodeFolioTable entries).length)
      (genericToTableOutCap X.length d out.length - (encodeFolioTable entries).length) *
    Assn.block scratch (genericToTableScratch X.length d G.n)

theorem genericToTable_meets {w : ℕ} {prog : Program} {f initP loopP : ℕ}
    (hp : prog.procs[f]? = some (genericToTableProg initP loopP))
    (hinit : Meets w prog initP ((genericToTableInitSpec w).withCost fun x _ =>
      genericToTableInitCost x.2.1.length x.1))
    (hloop : Meets w prog loopP ((genericToTableLoopSpec w).withCost fun x _ =>
      genericToTableLoopCost x.2.1.length x.2.2.1 (x.2.2.2.2.2.flatMap fun p => p.2.encode).length x.2.2.2.2.2.length)) :
    Meets w prog f ((genericToTableSpec w).withCost fun x _ =>
      genericToTableCost x.2.1.length x.2.2.1 x.1.n x.2.2.2.length) := by
  sep_enter ⟨G, X, d, out⟩ with hG hX_nd hX_lt hgen hgW hxW hgenW htblW hscrW h2mW hgnW houtW hnumCW h2K2W hKW
  wr_set a := X.length
  wr_set K := a + d
  wr_set rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  wr_set lblCap := 1 + 2 * K + a
  wr_set outCap := genericToTableOutCap a d out.length
  have hw1 : 1 < 2 ^ w := by wr_omega
  obtain ⟨raw, hraw_len, hout_eq_raw, hraw_spec, hraw_val, hraw_row_le, hraw_lbl_le⟩ :=
    genericToTable_extract_raw hX_nd hgen
  sep_apply (genericToTableScratch_split a d G.n scratch)
  have houtCap_pos : 1 ≤ outCap := by unfold outCap genericToTableOutCap; dsimp only; wr_omega
  have hscr_exp : scratch + (G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K + K) < 2 ^ w := by
    unfold genericToTableScratch at hscrW; exact hscrW
  have hscr_iso_exp : scratch + (G.n + G.n + rowBufLen + lblCap + 1 + (K * K + K * K + a + a) + K) < 2 ^ w := by
    unfold rowIsoScratch at hscr_exp; exact hscr_exp
  have hrowBufLen_W : 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a < 2 ^ w := by
    dsimp only [rowBufLen, K] at hscr_exp; wr_omega
  have h2KK_eq : 2 * K * K = 2 * (K * K) := by ring
  have hKK_W : K * K < 2 ^ w := by dsimp only [K] at h2K2W h2KK_eq ⊢; wr_omega
  have hG_enc_pos : 1 ≤ G.encode.length := by simp [Graph.encode]
  refine se_unpack_block
    (pre := [Assn.list gPtr G.encode, Assn.list xPtr X, Assn.list genPtr out,
      Assn.block tblOut outCap, Assn.block scratch G.n])
    (post := [Assn.block (scratch + G.n + G.n) rowBufLen,
      Assn.block (scratch + G.n + G.n + rowBufLen) lblCap,
      Assn.block (scratch + G.n + G.n + rowBufLen + lblCap) 1,
      Assn.block (scratch + G.n + G.n + rowBufLen + lblCap + 1) (rowIsoScratch a K),
      Assn.block (scratch + G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K) K]) fun br0 hbr0 => ?_
  simp only [List.cons_append, List.nil_append]
  sep_step -- gn := mem[gPtr]
  have hgn_eq : gn = G.n := ‹gn = _›
  subst hgn_eq
  sep_step -- K := a + d
  sep_step -- K2 := K * K
  wr_set K2v := K * K
  have hrbl_def : rowBufLen = 2 + K2v + K2v + 1 + K + K + a := by dsimp only [rowBufLen, K2v]; wr_omega
  have hlcap_def : lblCap = 1 + K + K + a := by dsimp only [lblCap]; wr_omega
  have hiso_def : rowIsoScratch a K = K2v + K2v + a + a := rfl
  sep_step -- rowBufLen := ...
  have hrbl_eq : rowBufLen_1 = rowBufLen := by wr_omega
  subst hrbl_eq
  sep_step -- lblCap := ...
  have hlcap_eq : lblCap_1 = lblCap := by wr_omega
  subst hlcap_eq
  sep_step -- xIdxPtr := scratch
  sep_step -- brOfPtr := xIdxPtr + gn
  sep_step -- rowBuf := brOfPtr + gn
  sep_step -- lblTmp := rowBuf + rowBufLen
  sep_step -- endRowCell := lblTmp + lblCap
  sep_step -- isoScr := endRowCell + 1
  sep_step -- permBuf := isoScr + K2 + K2 + a + a
  have hperm_eq : permBuf = scratch + G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K := by wr_omega
  subst hperm_eq
  sep_step from (G.n, X, outCap) -- initP(a, gn, xPtr, tblOut, xIdxPtr)
  wr_set xIdx := initXIdxStep X G.n a
  have hxIdx_len : xIdx.length = G.n := initXIdxStep_length X G.n a
  have hxIdx_spec : ∀ v < G.n, xIdx.getD v 0 = if v ∈ X then X.idxOf v else a :=
    fun v hv => initXIdx_full hX_nd hX_lt hv
  sep_apply (show Assn.list genPtr out = Assn.list genPtr (raw.flatMap fun p => p.2.encode) by rw [hout_eq_raw])
  sep_apply (show Assn.block (tblOut + 1) (outCap - 1) =
      Assn.block (tblOut + 1) (genericToTableOutCap a d (raw.flatMap fun p => p.2.encode).length - 1) by
    rw [← hout_eq_raw])
  have hflat_len : (raw.flatMap fun p => p.2.encode).length = out.length := by rw [← hout_eq_raw]
  have hgen_flatW : genPtr + (raw.flatMap fun p => p.2.encode).length < 2 ^ w := by rw [hflat_len]; exact hgenW
  have htbl_flatW : tblOut + genericToTableOutCap a d (raw.flatMap fun p => p.2.encode).length < 2 ^ w := by
    rw [hflat_len]; exact htblW
  have hout_flatW : (raw.flatMap fun p => p.2.encode).length + 2 < 2 ^ w := by rw [hflat_len]; exact houtW
  have hraw_lenW : raw.length + 2 < 2 ^ w := by rw [hraw_len]; exact hnumCW
  have hrbl2W : rowBufLen + 2 < 2 ^ w := by dsimp only [lblCap] at hscr_exp; wr_omega
  have hxIdxW : scratch + G.n < 2 ^ w := by wr_omega
  have hbrOfW : scratch + G.n + G.n < 2 ^ w := by wr_omega
  have hrowBufW : scratch + G.n + G.n + rowBufLen < 2 ^ w := by wr_omega
  have hlblTmpW : scratch + G.n + G.n + rowBufLen + lblCap < 2 ^ w := by wr_omega
  have hendCellW : scratch + G.n + G.n + rowBufLen + lblCap + 1 < 2 ^ w := by wr_omega
  have hisoScrW : scratch + G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K < 2 ^ w := by wr_omega
  have hpermBufW : scratch + G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K + K < 2 ^ w := by wr_omega
  have hloop_pre : GenericToTableLoopPre w G X d xIdx br0 raw gPtr genPtr tblOut scratch (scratch + G.n)
      (scratch + G.n + G.n) (scratch + G.n + G.n + rowBufLen)
      (scratch + G.n + G.n + rowBufLen + lblCap)
      (scratch + G.n + G.n + rowBufLen + lblCap + 1)
      (scratch + G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K) :=
    ⟨hG, hxIdx_len, hbr0, hxIdx_spec, hraw_len, hraw_spec, hraw_val, hraw_row_le, hraw_lbl_le,
     hgW, hgen_flatW, htbl_flatW, hxIdxW, hbrOfW, hrowBufW, hlblTmpW, hendCellW, hisoScrW, hpermBufW,
     h2mW, hout_flatW, hraw_lenW, hrbl2W, h2K2W, hKW⟩
  sep_step from (G, X, d, xIdx, br0, raw) -- endPtr := loopP(...)
  wr_set entries := genericDedupStep a raw raw.length
  have hft : IsFolioTable G X hX_nd d entries :=
    genericToTable_prove_ft hX_nd hgen hraw_len hout_eq_raw (fun i hi => (hraw_spec i hi).1) hraw_val
  have hent_le : (encodeFolioTable entries).length ≤ genericToTableOutCap X.length d out.length := by
    rw [hout_eq_raw]; exact ‹(encodeFolioTable entries).length ≤ _›
  sep_apply (show Assn.list genPtr (raw.flatMap fun p => p.2.encode) = Assn.list genPtr out by rw [← hout_eq_raw])
  sep_apply (show Assn.block (tblOut + (encodeFolioTable entries).length)
      (genericToTableOutCap a d (raw.flatMap fun p => p.2.encode).length - (encodeFolioTable entries).length) =
      Assn.block (tblOut + (encodeFolioTable entries).length)
        (genericToTableOutCap X.length d out.length - (encodeFolioTable entries).length) by
    rw [← hout_eq_raw])
  sep_apply (show Assn.list scratch xIdx * Assn.list (scratch + G.n) brEnd *
      Assn.block (scratch + G.n + G.n) rowBufLen *
      Assn.block (scratch + G.n + G.n + rowBufLen) lblCap *
      Assn.block (scratch + G.n + G.n + rowBufLen + lblCap) 1 *
      Assn.block (scratch + G.n + G.n + rowBufLen + lblCap + 1) (rowIsoScratch a K) *
      Assn.block (scratch + G.n + G.n + rowBufLen + lblCap + 1 + rowIsoScratch a K) K ≤
      Assn.block scratch (genericToTableScratch X.length d G.n) by
    rw [genericToTableScratch_split]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block hxIdx_len) (Assn.list_le_block ‹brEnd.length = G.n›)) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  have hcr : (genericToTableInitCost X.length G.n : ℤ) +
      (genericToTableLoopCost X.length d (raw.flatMap fun p => p.2.encode).length raw.length : ℤ) + 110 ≤
      (genericToTableCost a d G.n out.length : ℤ) := by
    rw [genericToTableCost_eq, ← hout_eq_raw, hraw_len]
    unfold genericToTableInitCost initXIdxCost genericToTableLoopCost
    dsimp only [a]; push_cast; wr_omega
  clear_value entries
  sep_step -- return endPtr
  exact ⟨hX_nd, hft⟩

/-! ## Section 3: Deterministic module `genericToTableMod` -/

/-- Deterministic linkable module bundling all `GenericToTable` procedures. -/
def genericToTableMod : Module String := ⟨[
  ("rm_initXIdx", fun _ => initXIdxProg),
  ("rm_scanOneChunkBranch", fun _ => scanOneChunkBranchProg),
  ("rm_scanChunkBranches", fun idx => scanChunkBranchesProg (idx "rm_scanOneChunkBranch")),
  ("rm_emitChunkEdges", fun _ => emitChunkEdgesProg),
  ("rm_reconstructOneChunk", fun idx => reconstructOneChunkProg (idx "rm_scanChunkBranches")
    (idx "rm_skipEncLists") (idx "rm_emitChunkEdges") (idx "copy")),
  ("rm_genericToTableInit", fun idx => genericToTableInitProg (idx "fill") (idx "rm_initXIdx")),
  ("rm_genericToTableAppend", fun idx => genericToTableAppendProg (idx "copy")),
  ("rm_genericToTableDedupAppend", fun idx => genericToTableDedupAppendProg
    (idx "rm_scanRowInSrc") (idx "rm_genericToTableAppend")),
  ("rm_genericToTableLoop", fun idx => genericToTableLoopProg
    (idx "rm_reconstructOneChunk") (idx "rm_genericToTableDedupAppend")),
  ("rm_genericToTable", fun idx => genericToTableProg
    (idx "rm_genericToTableInit") (idx "rm_genericToTableLoop"))
]⟩

theorem genericToTableMod_noRand : genericToTableMod.NoRand := by
  unfold genericToTableMod; wram_no_rand

end MinorDecomp
