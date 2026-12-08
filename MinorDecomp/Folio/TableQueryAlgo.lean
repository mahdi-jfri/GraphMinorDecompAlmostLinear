module

public import MinorDecomp.Folio.FewerNamesAlgo
public import MinorDecomp.Folio.RealizeAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Table Lookup and Canonical Folio-Vector Extraction

This file implements and verifies deterministic Word-RAM procedures for:
1. `tableLookupProg` / `tableLookup_meets`: scans `encodeFolioTable entries` for a row isomorphic
   to `R` (via `rowIsoCheckProg`) and emits the pulled-back `RowWitness` (via `pullbackWitnessProg`)
   on hit (`endOut > outPtr`), or returns `outPtr` on miss.
2. `extractFolioVecProg` / `extractFolioVec_meets`: given `rowTable a d` and either
   `encodeConcreteRows rows` (`srcMode = 0`) or `encodeFolioTable entries` (`srcMode = 1`),
   fills `vecOut[0 .. (rowTable a d).length - 1]` with `1`/`0` recording which canonical rows match
   an entry of the source table.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helpers for encoded folio tables and row lists -/

/-- Byte/word offset of entry `idx` inside `encodeFolioTable entries`. -/
def folioTableOff (entries : List (ConcreteRow × RowWitness)) (idx : ℕ) : ℕ :=
  1 + ((entries.take idx).flatMap fun p => p.1.encode ++ p.2.encode).length

theorem folioTableOff_zero (entries : List (ConcreteRow × RowWitness)) :
    folioTableOff entries 0 = 1 := by simp [folioTableOff]

theorem folioTableOff_succ (entries : List (ConcreteRow × RowWitness)) {idx : ℕ}
    (hidx : idx < entries.length) :
    folioTableOff entries (idx + 1) =
      folioTableOff entries idx + (entries[idx]'hidx).1.encode.length + (entries[idx]'hidx).2.encode.length := by
  unfold folioTableOff
  rw [List.take_succ_eq_append_getElem hidx, List.flatMap_append, List.flatMap_singleton,
    List.length_append, List.length_append]
  wr_omega

/-- Word offset of row `idx` inside `encodeConcreteRows rows`. -/
def concreteRowsOff (rows : List ConcreteRow) (idx : ℕ) : ℕ :=
  1 + ((rows.take idx).flatMap ConcreteRow.encode).length

theorem concreteRowsOff_zero (rows : List ConcreteRow) : concreteRowsOff rows 0 = 1 := by
  simp [concreteRowsOff]

theorem concreteRowsOff_succ (rows : List ConcreteRow) {idx : ℕ} (hidx : idx < rows.length) :
    concreteRowsOff rows (idx + 1) = concreteRowsOff rows idx + (rows[idx]'hidx).encode.length := by
  unfold concreteRowsOff
  rw [List.take_succ_eq_append_getElem hidx, List.flatMap_append, List.flatMap_singleton,
    List.length_append]
  wr_omega

theorem rowWitness_encode_length_pos (W : RowWitness) : 0 < W.encode.length := by
  unfold RowWitness.encode encLists encList; simp

/-- Scratch size needed by `tableLookupProg` for query row of order `rN` on `a` names:
`rowIsoScratch a rN + rN + (rN + rN)`. -/
def tableLookupScratch (a rN : ℕ) : ℕ :=
  rowIsoScratch a rN + rN + (rN + rN)

/-! ## Section 2: `skipSrcEntryProg`, `tableLookupHitProg`, and `tableLookupProg` -/

/-- Encoded words of a single source entry (row alone or row + witness). -/
def srcEntryWords : ConcreteRow ⊕ (ConcreteRow × RowWitness) → List ℕ
  | .inl R => R.encode
  | .inr e => e.1.encode ++ e.2.encode

/-- Mode bit of a single source entry (`0` for row alone, `1` for row + witness). -/
def srcEntryMode : ConcreteRow ⊕ (ConcreteRow × RowWitness) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Row component of a single source entry. -/
def srcEntryRow : ConcreteRow ⊕ (ConcreteRow × RowWitness) → ConcreteRow
  | .inl R => R
  | .inr e => e.1

/-- Skips one encoded entry at `sPos` (`srcMode = 0`: row only; `srcMode = 1`: row + witness). -/
wram_def skipSrcEntryProg (skipEncP : ℕ) (srcMode, sPos) {
  rM := mem[sPos + 1]
  p := skipEncP(sPos + 2 + rM + rM)
  if srcMode == 1 {
    p := skipEncP(p)
    p := skipEncP(p)
    jLen := mem[p]
    p := p + 1 + jLen
  } else {
    skip
  }
  return p
}

def skipSrcEntrySpec (w : ℕ) : Spec (ConcreteRow ⊕ (ConcreteRow × RowWitness)) where
  pre := fun ent args => ⨆ (sPos : ℕ),
    ⌜args = [srcEntryMode ent, sPos] ∧
      (srcEntryRow ent).labels.length = (srcEntryRow ent).graph.n ∧
      (match ent with
       | .inl _ => True
       | .inr e => e.2.branches.length = e.1.graph.n ∧
           e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
      sPos + (srcEntryWords ent).length < 2 ^ w ∧
      (srcEntryRow ent).graph.n + 2 < 2 ^ w ∧ (srcEntryRow ent).graph.m + 2 < 2 ^ w⌝ *
    Assn.list sPos (srcEntryWords ent)
  post := fun ent args res => ⨆ (sPos : ℕ),
    ⌜args = [srcEntryMode ent, sPos] ∧ res = sPos + (srcEntryWords ent).length⌝ *
    Assn.list sPos (srcEntryWords ent)

def skipSrcEntryCost (ent : ConcreteRow ⊕ (ConcreteRow × RowWitness)) : ℕ :=
  3 * rmSkipEncListsCost (srcEntryRow ent).graph.n + 100

private lemma graph_encode_len_early (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  simp [Graph.encode, encPairs, Graph.m]; wr_omega

theorem skipSrcEntry_meets {w : ℕ} {prog : Program} {f skipEncP : ℕ}
    (hp : prog.procs[f]? = some (skipSrcEntryProg skipEncP))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length)) :
    Meets w prog f ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent) := by
  sep_enter ent with hlbl hwt hsW hnW hmW
  have hw1 : 1 < 2 ^ w := by wr_omega
  cases ent with
  | inl R =>
    simp only [srcEntryMode, srcEntryRow, srcEntryWords] at hlbl hsW hnW hmW ⊢
    have hR_enc : R.encode = R.graph.encode ++ encLists R.labels := rfl
    have hR_glen : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_len_early R.graph
    have hR_len : R.encode.length = R.graph.encode.length + (encLists R.labels).length := by
      rw [hR_enc, List.length_append]
    have hR_rejoin : Assn.list sPos R.graph.encode *
        Assn.list (sPos + R.graph.encode.length) (encLists R.labels) =
        Assn.list sPos R.encode := by rw [hR_enc, Assn.list_append]
    sep_apply hR_rejoin.symm
    sep_step -- rM := mem[sPos + 1]
    have hrM_get : R.graph.encode[1]'(by wr_omega) = R.graph.m := rfl
    have hrM_eq : rM = R.graph.m := by rw [‹rM = _›]; exact hrM_get
    subst hrM_eq
    have hlp : sPos + 2 + R.graph.m + R.graph.m = sPos + R.graph.encode.length := by wr_omega
    sep_apply (show Assn.list (sPos + R.graph.encode.length) (encLists R.labels) =
        Assn.list (sPos + 2 + R.graph.m + R.graph.m) (encLists R.labels) by rw [hlp])
    sep_step from R.labels -- p := skipEncP(...)
    sep_apply (show Assn.list (sPos + 2 + R.graph.m + R.graph.m) (encLists R.labels) =
        Assn.list (sPos + R.graph.encode.length) (encLists R.labels) by rw [hlp])
    sep_apply hR_rejoin
    sep_step -- if srcMode == 1
    sep_step -- skip
    sep_step -- return p
    all_goals
      try simp only [srcEntryWords]
      try (have hsk : rmSkipEncListsCost R.labels.length = rmSkipEncListsCost R.graph.n := by rw [hlbl]
           unfold skipSrcEntryCost srcEntryRow; rw [hsk]; push_cast; wr_omega)
      try wr_omega
  | inr e =>
    simp only [srcEntryMode, srcEntryRow, srcEntryWords] at hlbl hwt hsW hnW hmW ⊢
    obtain ⟨hbrLen, htrLen, hjeLen⟩ := hwt
    have hR_enc : e.1.encode = e.1.graph.encode ++ encLists e.1.labels := rfl
    have hR_glen : e.1.graph.encode.length = 2 + 2 * e.1.graph.m := graph_encode_len_early e.1.graph
    have hR_len : e.1.encode.length = e.1.graph.encode.length + (encLists e.1.labels).length := by
      rw [hR_enc, List.length_append]
    have hW_enc : e.2.encode = encLists e.2.branches ++ encLists e.2.branchTrees ++ encList e.2.joinEdges := rfl
    have hW_len : e.2.encode.length = (encLists e.2.branches).length + (encLists e.2.branchTrees).length + (1 + e.2.joinEdges.length) := by
      rw [hW_enc, List.length_append, List.length_append]; simp [encList]; wr_omega
    have htot_len : (e.1.encode ++ e.2.encode).length = e.1.encode.length + e.2.encode.length := List.length_append
    have hall_rejoin : Assn.list sPos e.1.graph.encode *
        Assn.list (sPos + e.1.graph.encode.length) (encLists e.1.labels) *
        Assn.list (sPos + e.1.encode.length) (encLists e.2.branches) *
        Assn.list (sPos + e.1.encode.length + (encLists e.2.branches).length) (encLists e.2.branchTrees) *
        Assn.list (sPos + e.1.encode.length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length) (encList e.2.joinEdges) =
        Assn.list sPos (e.1.encode ++ e.2.encode) := by
      rw [Assn.list_append, hR_enc, Assn.list_append, hW_enc, Assn.list_append, Assn.list_append]
      simp only [List.length_append, ← Nat.add_assoc, mul_assoc]
    sep_apply hall_rejoin.symm
    sep_step -- rM := mem[sPos + 1]
    have hrM_get : e.1.graph.encode[1]'(by wr_omega) = e.1.graph.m := rfl
    have hrM_eq : rM = e.1.graph.m := by rw [‹rM = _›]; exact hrM_get
    subst hrM_eq
    have hlp : sPos + 2 + e.1.graph.m + e.1.graph.m = sPos + e.1.graph.encode.length := by wr_omega
    have hwp : sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length = sPos + e.1.encode.length := by wr_omega
    have htp : sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length =
        sPos + e.1.encode.length + (encLists e.2.branches).length := by wr_omega
    have hjp : sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length =
        sPos + e.1.encode.length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length := by wr_omega
    sep_apply (show Assn.list (sPos + e.1.graph.encode.length) (encLists e.1.labels) =
        Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m) (encLists e.1.labels) by rw [hlp])
    sep_step from e.1.labels -- p := skipEncP(...)
    sep_apply (show Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m) (encLists e.1.labels) =
        Assn.list (sPos + e.1.graph.encode.length) (encLists e.1.labels) by rw [hlp])
    sep_step -- if srcMode == 1
    sep_apply (show Assn.list (sPos + e.1.encode.length) (encLists e.2.branches) =
        Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length) (encLists e.2.branches) by rw [hwp])
    sep_step; sep_step from e.2.branches -- p := skipEncP(p)
    have hp1_val : p_1 = sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length := by
      rw [‹p_1 = _›, ‹p = _›]
    subst hp1_val
    sep_apply (show Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length) (encLists e.2.branches) =
        Assn.list (sPos + e.1.encode.length) (encLists e.2.branches) by rw [hwp])
    sep_apply (show Assn.list (sPos + e.1.encode.length + (encLists e.2.branches).length) (encLists e.2.branchTrees) =
        Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length) (encLists e.2.branchTrees) by rw [htp])
    sep_step; sep_step from e.2.branchTrees -- p := skipEncP(p)
    have hp2_val : p_1 = sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length :=
      ‹p_1 = _›
    subst hp2_val
    have hjlen_pos : 0 < (encList e.2.joinEdges).length := by simp [encList]
    sep_apply (show Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length) (encLists e.2.branchTrees) =
        Assn.list (sPos + e.1.encode.length + (encLists e.2.branches).length) (encLists e.2.branchTrees) by rw [htp])
    sep_apply (show Assn.list (sPos + e.1.encode.length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length) (encList e.2.joinEdges) =
        Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length) (encList e.2.joinEdges) by rw [hjp])
    sep_step; sep_step -- jLen := mem[p]
    have hjLen_eq : jLen = e.2.joinEdges.length := by simpa [encList] using ‹jLen = _›
    subst hjLen_eq
    sep_step -- p := p + 1 + jLen
    sep_apply (show Assn.list (sPos + 2 + e.1.graph.m + e.1.graph.m + (encLists e.1.labels).length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length) (encList e.2.joinEdges) =
        Assn.list (sPos + e.1.encode.length + (encLists e.2.branches).length + (encLists e.2.branchTrees).length) (encList e.2.joinEdges) by rw [hjp])
    sep_apply hall_rejoin
    sep_step -- return p
    all_goals
      try simp only [srcEntryWords]
      try (unfold skipSrcEntryCost srcEntryRow; rw [hlbl, hbrLen, htrLen]; push_cast; wr_omega)
      try wr_omega

/-- Flat hit handler for `tableLookupProg`: skips `e.1.labels` and pulls back `e.2` into `outPtr`. -/
wram_def tableLookupHitProg (skipEncP pullP : ℕ) (rPtr, pos, permBuf, outPtr, pullScr) {
  rM2 := mem[pos + 1]
  wPos := skipEncP(pos + 2 + rM2 + rM2)
  endOut := pullP(rPtr, pos, wPos, permBuf, outPtr, pullScr)
  return endOut
}

def tableLookupHitSpec (w : ℕ) : Spec (ℕ × ConcreteRow × ConcreteRow × List ℕ × RowWitness × ℕ) where
  pre := fun (a, R, R2, perm, W2, outCap) args =>
    ⨆ (rPtr : ℕ) (pos : ℕ) (permBuf : ℕ) (outPtr : ℕ) (pullScr : ℕ),
    ⌜args = [rPtr, pos, permBuf, outPtr, pullScr] ∧
      R.IsValid a ∧ R2.IsValid a ∧ isRowIsoPerm a R R2 perm = true ∧
      perm.length = R.graph.n ∧
      W2.branches.length = R2.graph.n ∧ W2.branchTrees.length = R2.graph.n ∧
      W2.joinEdges.length = R2.graph.m ∧ W2.encode.length ≤ outCap ∧
      rPtr + R.encode.length < 2 ^ w ∧
      pos + R2.encode.length + W2.encode.length < 2 ^ w ∧
      permBuf + R.graph.n < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧
      pullScr + (R.graph.n + R.graph.n) < 2 ^ w ∧
      R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w ∧
      R2.graph.n + 2 < 2 ^ w ∧ R2.graph.m + 2 < 2 ^ w⌝ *
    Assn.list rPtr R.encode *
    Assn.list pos (R2.encode ++ W2.encode) *
    Assn.list permBuf perm *
    Assn.block outPtr outCap *
    Assn.block pullScr (R.graph.n + R.graph.n)
  post := fun (_a, R, R2, perm, W2, outCap) args endOut =>
    ⨆ (rPtr : ℕ) (pos : ℕ) (permBuf : ℕ) (outPtr : ℕ) (pullScr : ℕ),
    let W₁ := W2.pullback R R2 perm
    ⌜args = [rPtr, pos, permBuf, outPtr, pullScr] ∧
      endOut = outPtr + W₁.encode.length ∧
      W₁.encode.length ≤ outCap⌝ *
    Assn.list rPtr R.encode *
    Assn.list pos (R2.encode ++ W2.encode) *
    Assn.list permBuf perm *
    Assn.list outPtr W₁.encode *
    Assn.block (outPtr + W₁.encode.length) (outCap - W₁.encode.length) *
    Assn.block pullScr (R.graph.n + R.graph.n)

def tableLookupHitCost (R R2 : ConcreteRow) (perm : List ℕ) (W2 : RowWitness) : ℕ :=
  rmSkipEncListsCost R2.labels.length + pullbackWitnessCost R R2 perm W2 + 80

/-- Looks up query row `R` (at `rPtr`, on `a` names) in `encodeFolioTable entries` (at `tblPtr`).
On hit, writes a pulled-back witness `W₁` at `outPtr` and returns `outPtr + W₁.encode.length > outPtr`;
on miss, returns `outPtr`. -/
wram_def tableLookupProg (isoP hitP skipEntryP : ℕ) (a, rPtr, tblPtr, outPtr, scratch) {
  rN := mem[rPtr]
  isoScr := scratch
  permBuf := isoScr + rN * rN + rN * rN + a + a
  pullScr := permBuf + rN
  cnt := mem[tblPtr]
  pos := tblPtr + 1
  idx := 0
  while idx < cnt {
    ok := isoP(a, rPtr, pos, isoScr, permBuf)
    if ok == 1 {
      endOut := hitP(rPtr, pos, permBuf, outPtr, pullScr)
      return endOut
    } else {
      pos := skipEntryP(1, pos)
      idx := idx + 1
    }
  }
  return outPtr
}

/-- Result predicate of `tableLookupProg`:
- hit (`endOut > outPtr`): `∃ e ∈ entries, ∃ perm, isRowIsoPerm a R e.1 perm = true ∧ W = e.2.pullback R e.1 perm`
- miss (`endOut = outPtr`): `∀ e ∈ entries, rowIsoCheck a R e.1 = false`. -/
def TableLookupResult (a : ℕ) (R : ConcreteRow) (entries : List (ConcreteRow × RowWitness)) :
    Option RowWitness → Prop
  | some W => ∃ e ∈ entries, ∃ perm, isRowIsoPerm a R e.1 perm = true ∧ W = e.2.pullback R e.1 perm
  | none => ∀ e ∈ entries, rowIsoCheck a R e.1 = false

def tableLookupSpec (w : ℕ) : Spec (ℕ × ConcreteRow × List (ConcreteRow × RowWitness) × ℕ) where
  pre := fun (a, R, entries, outCap) args => ⨆ (rPtr : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    ⌜args = [a, rPtr, tblPtr, outPtr, scratch] ∧
      R.IsValid a ∧
      (∀ e ∈ entries, e.1.IsValid a ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧ e.2.encode.length ≤ outCap ∧
        e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
      rPtr + R.encode.length < 2 ^ w ∧
      tblPtr + (encodeFolioTable entries).length < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧
      scratch + tableLookupScratch a R.graph.n < 2 ^ w ∧
      entries.length + 2 < 2 ^ w ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list rPtr R.encode *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.block outPtr outCap *
    Assn.block scratch (tableLookupScratch a R.graph.n)
  post := fun (a, R, entries, outCap) args endOut => ⨆ (rPtr : ℕ) (tblPtr : ℕ) (outPtr : ℕ) (scratch : ℕ)
      (res : Option RowWitness),
    let words := match res with | some W => W.encode | none => []
    ⌜args = [a, rPtr, tblPtr, outPtr, scratch] ∧
      endOut = outPtr + words.length ∧
      (res.isSome ↔ outPtr < endOut) ∧
      TableLookupResult a R entries res⌝ *
    Assn.list rPtr R.encode *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.list outPtr words *
    Assn.block (outPtr + words.length) (outCap - words.length) *
    Assn.block scratch (tableLookupScratch a R.graph.n)

def tableLookupMaxPer (a : ℕ) (R : ConcreteRow) (entries : List (ConcreteRow × RowWitness)) : ℕ :=
  let maxRowN := entries.foldl (fun acc e => max acc e.1.graph.n) R.graph.n
  let maxRowM := entries.foldl (fun acc e => max acc e.1.graph.m) R.graph.m
  let maxWLen := entries.foldl (fun acc e => max acc e.2.encode.length) 0
  (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
  (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
  20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) +
  3 * rmSkipEncListsCost maxRowN +
  2 * indexEncListsCost R.graph.n + 50 * maxWLen + 120 * R.graph.n + R.graph.m * (80 * maxRowM + 90) + 1500

def tableLookupCost (a : ℕ) (R : ConcreteRow) (entries : List (ConcreteRow × RowWitness)) : ℕ :=
  entries.length * tableLookupMaxPer a R entries + 200

/-- Helper: when `isRowIsoPerm a R₁ R₂ perm = true` and `R₁, R₂` are valid (hence simple),
`R₁.graph.m = R₂.graph.m` and every edge of `R₁` maps to an edge of `R₂`. -/
theorem rowIsoPerm_edges_match {a : ℕ} {R₁ R₂ : ConcreteRow}
    (hR₁ : R₁.IsValid a) (hR₂ : R₂.IsValid a) {perm : List ℕ}
    (hiso : isRowIsoPerm a R₁ R₂ perm = true) :
    R₁.graph.m = R₂.graph.m ∧
    (∀ j (hj : j < R₁.graph.m),
      let e := R₁.graph.edges[j]'hj
      let pu := perm.getD e.1 0
      let pv := perm.getD e.2 0
      ∃ k < R₂.graph.m,
        let e2 := R₂.graph.edges.getD k (0, 0)
        (e2.1 = pu ∧ e2.2 = pv) ∨ (e2.1 = pv ∧ e2.2 = pu)) := by
  have hn : R₁.graph.n = R₂.graph.n := by
    unfold isRowIsoPerm at hiso; simp only [Bool.and_eq_true, beq_iff_eq] at hiso; exact hiso.1.1
  have hp : isPermOf R₁.graph.n perm = true := by
    unfold isRowIsoPerm at hiso; simp only [Bool.and_eq_true] at hiso; exact hiso.1.2
  have hadj : ∀ u < R₁.graph.n, ∀ v < R₁.graph.n,
      folioAdjBool R₁.graph u v = folioAdjBool R₂.graph (perm.getD u R₁.graph.n) (perm.getD v R₁.graph.n) := by
    unfold isRowIsoPerm at hiso
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hiso
    intro u hu v hv; exact (hiso.2 u hu).2 v hv
  have hp' := isPermOf_eq_true_iff.mp hp
  have hperm0 : ∀ u < R₁.graph.n, perm.getD u 0 = perm.getD u R₁.graph.n := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have hmatch : ∀ j (hj : j < R₁.graph.m),
      let e := R₁.graph.edges[j]'hj
      let pu := perm.getD e.1 0
      let pv := perm.getD e.2 0
      ∃ k < R₂.graph.m,
        let e2 := R₂.graph.edges.getD k (0, 0)
        (e2.1 = pu ∧ e2.2 = pv) ∨ (e2.1 = pv ∧ e2.2 = pu) := by
    intro j hj
    wr_set e := R₁.graph.edges[j]'hj
    have hlt := hR₁.1.1 e (List.getElem_mem hj)
    have hne : e.1 ≠ e.2 := hR₁.1.2.1 e (List.getElem_mem hj)
    have ha1 : folioAdjBool R₁.graph e.1 e.2 = true :=
      adjBool_eq_true_iff.mpr ⟨hne, e, List.getElem_mem hj, Or.inl ⟨rfl, rfl⟩⟩
    rw [hadj e.1 hlt.1 e.2 hlt.2, ← hperm0 e.1 hlt.1, ← hperm0 e.2 hlt.2] at ha1
    obtain ⟨_, e2, he2_mem, he2_j⟩ := adjBool_eq_true_iff.mp ha1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he2_mem
    refine ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    rcases he2_j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  refine ⟨?_, hmatch⟩
  -- Bijection on `Sym2 ℕ` edge sets via `permToEquiv hp` shows `R₁.graph.m = R₂.graph.m`
  have hcard_eq : ∀ G : Graph, G.IsSimple → G.m = (G.edges.map fun e => s(e.1, e.2)).toFinset.card := fun G hGs => by
    rw [List.toFinset_card_of_nodup hGs.2.2, List.length_map]; rfl
  rw [hcard_eq R₁.graph hR₁.1, hcard_eq R₂.graph hR₂.1]
  let f : Sym2 ℕ → Sym2 ℕ := Sym2.map fun u => if hu : u < R₁.graph.n then (permToEquiv hp ⟨u, hu⟩).1 else u
  refine Finset.card_bij (fun s _ => f s) ?_ ?_ ?_
  · intro s hs
    simp only [List.mem_toFinset, List.mem_map] at hs ⊢
    obtain ⟨e, he, rfl⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hlt := hR₁.1.1 _ (List.getElem_mem hj)
    obtain ⟨k, hk, he2⟩ := hmatch j hj
    refine ⟨R₂.graph.edges[k]'hk, List.getElem_mem hk, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at he2
    have h1 : f s((R₁.graph.edges[j]'hj).1, (R₁.graph.edges[j]'hj).2) =
        s(perm.getD (R₁.graph.edges[j]'hj).1 0, perm.getD (R₁.graph.edges[j]'hj).2 0) := by
      change s(if hu : (R₁.graph.edges[j]'hj).1 < R₁.graph.n then (permToEquiv hp ⟨_, hu⟩).1 else _,
               if hv : (R₁.graph.edges[j]'hj).2 < R₁.graph.n then (permToEquiv hp ⟨_, hv⟩).1 else _) = _
      simp only [hlt.1, hlt.2, ↓reduceDIte]
      change s(perm.getD _ R₁.graph.n, perm.getD _ R₁.graph.n) = _
      rw [hperm0 _ hlt.1, hperm0 _ hlt.2]
    rw [h1]
    rcases he2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, Sym2.eq_swap]
  · intro s₁ hs₁ s₂ hs₂ hfeq
    simp only [List.mem_toFinset, List.mem_map] at hs₁ hs₂
    obtain ⟨e₁, he₁, rfl⟩ := hs₁; obtain ⟨e₂, he₂, rfl⟩ := hs₂
    have hlt1 := hR₁.1.1 e₁ he₁; have hlt2 := hR₁.1.1 e₂ he₂
    change s(if hu : e₁.1 < R₁.graph.n then (permToEquiv hp ⟨_, hu⟩).1 else _,
             if hv : e₁.2 < R₁.graph.n then (permToEquiv hp ⟨_, hv⟩).1 else _) =
           s(if hu : e₂.1 < R₁.graph.n then (permToEquiv hp ⟨_, hu⟩).1 else _,
             if hv : e₂.2 < R₁.graph.n then (permToEquiv hp ⟨_, hv⟩).1 else _) at hfeq
    simp only [hlt1.1, hlt1.2, hlt2.1, hlt2.2, ↓reduceDIte] at hfeq
    have hinj := (permToEquiv hp).injective
    rcases Sym2.eq_iff.mp hfeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha := congrArg Fin.val (hinj (Fin.ext h1)); have hb := congrArg Fin.val (hinj (Fin.ext h2))
      simp only at ha hb; rw [ha, hb]
    · have ha := congrArg Fin.val (hinj (Fin.ext h1)); have hb := congrArg Fin.val (hinj (Fin.ext h2))
      simp only at ha hb; rw [ha, hb, Sym2.eq_swap]
  · intro s hs
    simp only [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨e2, he2, rfl⟩ := hs
    have hlt2 := hR₂.1.1 e2 he2; have hne2 := hR₂.1.2.1 e2 he2
    obtain ⟨⟨u₁, hu₁⟩, hpu₁⟩ := (permToEquiv hp).surjective ⟨e2.1, by wr_omega⟩
    obtain ⟨⟨v₁, hv₁⟩, hpv₁⟩ := (permToEquiv hp).surjective ⟨e2.2, by wr_omega⟩
    have hu1_eq : perm.getD u₁ R₁.graph.n = e2.1 := congrArg Fin.val hpu₁
    have hv1_eq : perm.getD v₁ R₁.graph.n = e2.2 := congrArg Fin.val hpv₁
    have ha2 : folioAdjBool R₂.graph e2.1 e2.2 = true :=
      adjBool_eq_true_iff.mpr ⟨hne2, e2, he2, Or.inl ⟨rfl, rfl⟩⟩
    have ha1 : folioAdjBool R₁.graph u₁ v₁ = true := by rw [hadj u₁ hu₁ v₁ hv₁, hu1_eq, hv1_eq]; exact ha2
    obtain ⟨_, e1, he1, he1_j⟩ := adjBool_eq_true_iff.mp ha1
    refine ⟨s(e1.1, e1.2), List.mem_toFinset.mpr (List.mem_map.mpr ⟨e1, he1, rfl⟩), ?_⟩
    have hlt1 := hR₁.1.1 e1 he1
    change s(if hu : e1.1 < R₁.graph.n then (permToEquiv hp ⟨_, hu⟩).1 else _,
             if hv : e1.2 < R₁.graph.n then (permToEquiv hp ⟨_, hv⟩).1 else _) = _
    simp only [hlt1.1, hlt1.2, ↓reduceDIte]
    change s(perm.getD e1.1 R₁.graph.n, perm.getD e1.2 R₁.graph.n) = _
    rcases he1_j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hu1_eq, hv1_eq]
    · rw [h1, h2, hu1_eq, hv1_eq, Sym2.eq_swap]

private lemma folioTable_split (entries : List (ConcreteRow × RowWitness)) {idx : ℕ}
    (hidx : idx < entries.length) :
    encodeFolioTable entries =
      (entries.length :: (entries.take idx).flatMap fun p => p.1.encode ++ p.2.encode) ++
      (entries[idx]'hidx).1.encode ++
      (entries[idx]'hidx).2.encode ++
      ((entries.drop (idx + 1)).flatMap fun p => p.1.encode ++ p.2.encode) := by
  have hsplit : entries = entries.take idx ++ (entries[idx]'hidx) :: entries.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx entries]
    congr 1; exact List.drop_eq_getElem_cons hidx
  unfold encodeFolioTable
  simp only [List.cons_append, List.append_assoc]
  congr 1
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma encLists_labels_len_le {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a) :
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

private lemma foldl_max_ge {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x t ih => exact le_trans (le_max_left _ _) (ih (max init (f x)))

private lemma foldl_max_mem {α : Type*} (f : α → ℕ) {xs : List α} {x : α} (hx : x ∈ xs) (init : ℕ) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons y t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (le_max_right init (f x)) (foldl_max_ge f t _)
    · exact ih ht (max init (f y))

private lemma graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  simp [Graph.encode, encPairs, Graph.m]; wr_omega

private lemma tableLookupScratch_split (a rN scratch : ℕ) :
    Assn.block scratch (tableLookupScratch a rN) =
      Assn.block scratch (rowIsoScratch a rN) *
      Assn.block (scratch + rowIsoScratch a rN) rN *
      Assn.block (scratch + rowIsoScratch a rN + rN) (rN + rN) := by
  unfold tableLookupScratch
  rw [Assn.block_add, Assn.block_add, Nat.add_assoc]

private lemma tableLookup_hit_cost_le {a : ℕ} {R : ConcreteRow} {entries : List (ConcreteRow × RowWitness)}
    {e : ConcreteRow × RowWitness} {perm : List ℕ}
    (hR : R.IsValid a) (heR : e.1.IsValid a) (he_mem : e ∈ entries)
    (hbrLen : e.2.branches.length = e.1.graph.n) (htrLen : e.2.branchTrees.length = e.1.graph.n)
    (hjeLen : e.2.joinEdges.length = e.1.graph.m)
    (hiso_t : isRowIsoPerm a R e.1 perm = true) (hperm_len : perm.length = R.graph.n) :
    rowIsoCheckCost a R e.1 + rmSkipEncListsCost e.1.labels.length + pullbackWitnessCost R e.1 perm e.2 + 120 ≤
      tableLookupMaxPer a R entries := by
  unfold tableLookupMaxPer; dsimp only
  wr_set maxRowN := entries.foldl (fun acc e => max acc e.1.graph.n) R.graph.n
  wr_set maxRowM := entries.foldl (fun acc e => max acc e.1.graph.m) R.graph.m
  wr_set maxWLen := entries.foldl (fun acc e => max acc e.2.encode.length) 0
  have hRN_le : R.graph.n ≤ maxRowN := foldl_max_ge (fun p : ConcreteRow × RowWitness => p.1.graph.n) entries R.graph.n
  have heN_le : e.1.graph.n ≤ maxRowN := foldl_max_mem (fun p : ConcreteRow × RowWitness => p.1.graph.n) he_mem R.graph.n
  have hRM_le : R.graph.m ≤ maxRowM := foldl_max_ge (fun p : ConcreteRow × RowWitness => p.1.graph.m) entries R.graph.m
  have heM_le : e.1.graph.m ≤ maxRowM := foldl_max_mem (fun p : ConcreteRow × RowWitness => p.1.graph.m) he_mem R.graph.m
  have heW_le : e.2.encode.length ≤ maxWLen := foldl_max_mem (fun p : ConcreteRow × RowWitness => p.2.encode.length) he_mem 0
  have hiso_cost_le : rowIsoCheckCost a R e.1 ≤
      (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
      (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
      20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) + 200 := by
    unfold rowIsoCheckCost fillAdjMatCost fillLabelOfNameCost; dsimp only
    have h1 : R.graph.n * R.graph.n ≤ maxRowN * maxRowN := Nat.mul_le_mul hRN_le hRN_le
    have h2 : e.1.graph.n * e.1.graph.n ≤ maxRowN * maxRowN := Nat.mul_le_mul heN_le heN_le
    have h3 := encLists_labels_len_le hR
    have h4 := encLists_labels_len_le heR
    wr_omega
  have hskip_le : rmSkipEncListsCost e.1.labels.length ≤ rmSkipEncListsCost maxRowN := by
    unfold rmSkipEncListsCost; rw [heR.2.1]; wr_omega
  have hadjM := rowIsoPerm_edges_match hR heR hiso_t
  have hlen_pb := pullback_encode_length_eq hR heR hiso_t hbrLen htrLen hjeLen hadjM.1
  wr_set W₁ := e.2.pullback R e.1 perm
  have hpb_cost_le : pullbackWitnessCost R e.1 perm e.2 ≤
      2 * indexEncListsCost R.graph.n + 50 * maxWLen + 120 * R.graph.n + R.graph.m * (80 * maxRowM + 90) + 450 := by
    unfold pullbackWitnessCost emitPermEncListsCost
    have hbr1_le : (encLists ((List.range perm.length).map fun u => e.2.branches.getD (perm.getD u 0) [])).length ≤ W₁.encode.length := by
      have : W₁.encode = encLists W₁.branches ++ encLists W₁.branchTrees ++ encList W₁.joinEdges := rfl
      rw [this, List.length_append, List.length_append]
      have : W₁.branches = (List.range perm.length).map fun u => e.2.branches.getD (perm.getD u 0) [] := by
        simp [W₁, RowWitness.pullback, hperm_len]
      rw [this]; wr_omega
    have htr1_le : (encLists ((List.range perm.length).map fun u => e.2.branchTrees.getD (perm.getD u 0) [])).length ≤ W₁.encode.length := by
      have : W₁.encode = encLists W₁.branches ++ encLists W₁.branchTrees ++ encList W₁.joinEdges := rfl
      rw [this, List.length_append, List.length_append]
      have : W₁.branchTrees = (List.range perm.length).map fun u => e.2.branchTrees.getD (perm.getD u 0) [] := by
        simp [W₁, RowWitness.pullback, hperm_len]
      rw [this]; wr_omega
    have hmul_m : R.graph.m * (80 * e.1.graph.m + 90) ≤ R.graph.m * (80 * maxRowM + 90) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    rw [hlen_pb] at hbr1_le htr1_le
    dsimp only
    rw [hperm_len] at hbr1_le htr1_le ⊢
    wr_omega
  wr_omega

private lemma tableLookup_miss_cost_le {a : ℕ} {R : ConcreteRow} {entries : List (ConcreteRow × RowWitness)}
    {e : ConcreteRow × RowWitness}
    (hR : R.IsValid a) (heR : e.1.IsValid a) (he_mem : e ∈ entries)
    (hbrLen : e.2.branches.length = e.1.graph.n) (htrLen : e.2.branchTrees.length = e.1.graph.n) :
    rowIsoCheckCost a R e.1 + rmSkipEncListsCost e.1.labels.length +
      rmSkipEncListsCost e.2.branches.length + rmSkipEncListsCost e.2.branchTrees.length + 250 ≤
      tableLookupMaxPer a R entries := by
  unfold tableLookupMaxPer; dsimp only
  wr_set maxRowN := entries.foldl (fun acc e => max acc e.1.graph.n) R.graph.n
  wr_set maxRowM := entries.foldl (fun acc e => max acc e.1.graph.m) R.graph.m
  have hRN_le : R.graph.n ≤ maxRowN := foldl_max_ge (fun p : ConcreteRow × RowWitness => p.1.graph.n) entries R.graph.n
  have heN_le : e.1.graph.n ≤ maxRowN := foldl_max_mem (fun p : ConcreteRow × RowWitness => p.1.graph.n) he_mem R.graph.n
  have hRM_le : R.graph.m ≤ maxRowM := foldl_max_ge (fun p : ConcreteRow × RowWitness => p.1.graph.m) entries R.graph.m
  have heM_le : e.1.graph.m ≤ maxRowM := foldl_max_mem (fun p : ConcreteRow × RowWitness => p.1.graph.m) he_mem R.graph.m
  have hiso_cost_le : rowIsoCheckCost a R e.1 ≤
      (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
      (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
      20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) + 200 := by
    unfold rowIsoCheckCost fillAdjMatCost fillLabelOfNameCost; dsimp only
    have h1 : R.graph.n * R.graph.n ≤ maxRowN * maxRowN := Nat.mul_le_mul hRN_le hRN_le
    have h2 : e.1.graph.n * e.1.graph.n ≤ maxRowN * maxRowN := Nat.mul_le_mul heN_le heN_le
    have h3 := encLists_labels_len_le hR
    have h4 := encLists_labels_len_le heR
    wr_omega
  have hskip1 : rmSkipEncListsCost e.1.labels.length ≤ rmSkipEncListsCost maxRowN := by
    unfold rmSkipEncListsCost; rw [heR.2.1]; wr_omega
  have hskip2 : rmSkipEncListsCost e.2.branches.length ≤ rmSkipEncListsCost maxRowN := by
    unfold rmSkipEncListsCost; rw [hbrLen]; wr_omega
  have hskip3 : rmSkipEncListsCost e.2.branchTrees.length ≤ rmSkipEncListsCost maxRowN := by
    unfold rmSkipEncListsCost; rw [htrLen]; wr_omega
  wr_omega

set_option maxHeartbeats 600000 in
theorem tableLookupHit_meets {w : ℕ} {prog : Program} {f skipEncP pullP : ℕ}
    (hp : prog.procs[f]? = some (tableLookupHitProg skipEncP pullP))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (hpull : Meets w prog pullP ((pullbackWitnessSpec w).withCost fun x _ =>
      pullbackWitnessCost x.1 x.2.1 x.2.2.1 x.2.2.2.1)) :
    Meets w prog f ((tableLookupHitSpec w).withCost fun x _ =>
      tableLookupHitCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨a, R, R2, perm, W2, outCap⟩ with hR hR2 hiso_t hperm_len hbrLen htrLen hjeLen hwCap hrW hposW hpbW houtW hpsW hrNW hrMW hr2NW hr2MW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hn_eq : R.graph.n = R2.graph.n := by
    unfold isRowIsoPerm at hiso_t; simp only [Bool.and_eq_true, beq_iff_eq] at hiso_t; exact hiso_t.1.1
  have hp_t : isPermOf R.graph.n perm = true := by
    unfold isRowIsoPerm at hiso_t; simp only [Bool.and_eq_true] at hiso_t; exact hiso_t.1.2
  have hplt : ∀ u < R.graph.n, perm.getD u 0 < R.graph.n := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have := (isPermOf_eq_true_iff.mp hp_t).2.1 u hu
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hadjM := rowIsoPerm_edges_match hR hR2 hiso_t
  have hlen_pb := pullback_encode_length_eq hR hR2 hiso_t hbrLen htrLen hjeLen hadjM.1
  have hRg_le : R.graph.encode.length ≤ R.encode.length := by simp [ConcreteRow.encode]
  have hR2_enc : R2.encode = R2.graph.encode ++ encLists R2.labels := rfl
  have hR2_glen : R2.graph.encode.length = 2 + 2 * R2.graph.m := graph_encode_len R2.graph
  have hR2_len : R2.encode.length = R2.graph.encode.length + (encLists R2.labels).length := by
    rw [hR2_enc, List.length_append]
  have hr_rejoin : Assn.list rPtr R.graph.encode *
      Assn.list (rPtr + R.graph.encode.length) (encLists R.labels) =
      Assn.list rPtr R.encode := by rw [ConcreteRow.encode, Assn.list_append]
  have hpos_rejoin : Assn.list pos R2.graph.encode *
      Assn.list (pos + R2.graph.encode.length) (encLists R2.labels) *
      Assn.list (pos + R2.encode.length) W2.encode =
      Assn.list pos (R2.encode ++ W2.encode) := by
    rw [Assn.list_append, hR2_enc, Assn.list_append]
  sep_apply hr_rejoin.symm
  sep_apply hpos_rejoin.symm
  sep_step -- rM2 := mem[pos + 1]
  have hrM2_get : R2.graph.encode[1]'(by wr_omega) = R2.graph.m := rfl
  have hrM2_eq : rM2 = R2.graph.m := by rw [‹rM2 = _›]; exact hrM2_get
  subst hrM2_eq
  have hlpos_eq : pos + 2 + R2.graph.m + R2.graph.m = pos + R2.graph.encode.length := by wr_omega
  have hwpos_eq : pos + 2 + R2.graph.m + R2.graph.m + (encLists R2.labels).length = pos + R2.encode.length := by wr_omega
  have hR2_lblW : R2.labels.length + 2 < 2 ^ w := by rw [hR2.2.1]; exact hr2NW
  have hR_val : R.graph.IsValid := hR.1.1
  have hR2_val : R2.graph.IsValid := hR2.1.1
  have hmatch := hadjM.2
  sep_apply (show Assn.list (pos + R2.graph.encode.length) (encLists R2.labels) =
      Assn.list (pos + 2 + R2.graph.m + R2.graph.m) (encLists R2.labels) by rw [hlpos_eq])
  sep_step from R2.labels -- wPos := skipEncP(...)
  sep_apply (show Assn.list (pos + 2 + R2.graph.m + R2.graph.m) (encLists R2.labels) =
      Assn.list (pos + R2.graph.encode.length) (encLists R2.labels) by rw [hlpos_eq])
  sep_apply (show Assn.list (pos + R2.encode.length) W2.encode =
      Assn.list (pos + 2 + R2.graph.m + R2.graph.m + (encLists R2.labels).length) W2.encode by rw [hwpos_eq])
  sep_step from (R, R2, perm, W2, outCap) -- endOut := pullP(...)
  sep_apply (show Assn.list (pos + 2 + R2.graph.m + R2.graph.m + (encLists R2.labels).length) W2.encode =
      Assn.list (pos + R2.encode.length) W2.encode by rw [hwpos_eq])
  sep_apply hpos_rejoin
  sep_apply hr_rejoin
  sep_step -- return endOut
  all_goals
    try (unfold tableLookupHitCost; push_cast; wr_omega)

set_option maxHeartbeats 800000 in
theorem tableLookup_meets {w : ℕ} {prog : Program} {f isoP hitP skipEntryP : ℕ}
    (hp : prog.procs[f]? = some (tableLookupProg isoP hitP skipEntryP))
    (hiso : Meets w prog isoP ((rowIsoCheckSpec w).withCost fun x _ => rowIsoCheckCost x.1 x.2.1 x.2.2))
    (hhit : Meets w prog hitP ((tableLookupHitSpec w).withCost fun x _ =>
      tableLookupHitCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1))
    (hskipE : Meets w prog skipEntryP ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent)) :
    Meets w prog f ((tableLookupSpec w).withCost fun x _ => tableLookupCost x.1 x.2.1 x.2.2.1) := by
  sep_enter ⟨a, R, entries, outCap⟩ with hR hent hrW htblW houtW hscrW hcntW hrNW hmW haW
  wr_set rN := R.graph.n
  have hw1 : 1 < 2 ^ w := by wr_omega
  have htbl_pos : 1 ≤ (encodeFolioTable entries).length := by simp [encodeFolioTable]
  have hr_len_pos : 1 ≤ R.encode.length := by simp [ConcreteRow.encode, Graph.encode]
  have hr_get0 : R.encode[0]'(by wr_omega) = rN := rfl
  have htbl_get0 : (encodeFolioTable entries)[0]'(by wr_omega) = entries.length := rfl
  have hscrW' : scratch + (rN * rN + rN * rN + a + a + rN + (rN + rN)) < 2 ^ w := hscrW
  sep_apply (tableLookupScratch_split a rN scratch)
  sep_step -- rN := mem[rPtr]
  have hrN1_eq : rN_1 = rN := ‹rN_1 = R.encode[0]›
  subst hrN1_eq
  sep_step -- isoScr := scratch
  sep_step -- permBuf := isoScr + rN*rN + rN*rN + a + a
  have hpermBuf_eq : permBuf = scratch + rowIsoScratch a rN := by
    have := ‹permBuf = _›; unfold rowIsoScratch; wr_omega
  subst hpermBuf_eq
  sep_step -- pullScr := permBuf + rN
  sep_step -- cnt := mem[tblPtr]
  have hcnt_eq : cnt = entries.length := ‹cnt = _›
  subst hcnt_eq
  sep_step -- pos := tblPtr + 1
  sep_step -- idx := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let idx := st.1; let ok_ := st.2.1; let endOut_ := st.2.2
      ⟨[a, rPtr, tblPtr, outPtr, scratch, rN, scratch, scratch + rowIsoScratch a rN,
        scratch + rowIsoScratch a rN + rN, entries.length, tblPtr + folioTableOff entries idx, idx,
        ok_, endOut_],
       idx ≤ entries.length ∧
         (∀ k (hk : k < entries.length), k < idx → rowIsoCheck a R (entries[k]'hk).1 = false),
       (entries.length - idx) * tableLookupMaxPer a R entries + 40,
       [Assn.list rPtr R.encode, Assn.list tblPtr (encodeFolioTable entries),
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
    obtain ⟨heR, hbrLen, htrLen, hjeLen, hwCap, heNW, heMW⟩ := hent e he_mem
    have hsp := folioTable_split entries hidx_lt
    wr_set tPre := entries.length :: (entries.take idx).flatMap fun p => p.1.encode ++ p.2.encode
    wr_set tSuf := (entries.drop (idx + 1)).flatMap fun p => p.1.encode ++ p.2.encode
    have htPre_len : tPre.length = folioTableOff entries idx := by simp [tPre, folioTableOff]; wr_omega
    have hsp2 : encodeFolioTable entries = tPre ++ (e.1.encode ++ e.2.encode) ++ tSuf := by
      dsimp only [e]; rw [hsp]; simp only [List.append_assoc]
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
    sep_apply htbl_rejoin.symm
    sep_apply he_rejoin.symm
    sep_step from (a, R, e.1) -- ok := isoP(...)
    sep_apply he_rejoin
    sep_step -- if ok == 1
    · have hok1 : (if rowIsoCheck a R e.1 = true then 1 else 0) = 1 := by
        rw [← ‹ok = if rowIsoCheck a R e.1 = true then 1 else 0›]; exact ‹ok = 1›
      have hiso_t : isRowIsoPerm a R e.1 perm = true :=
        ‹(if rowIsoCheck a R e.1 = true then 1 else 0) = 1 → isRowIsoPerm a R e.1 perm = true› hok1
      have hperm_len : perm.length = R.graph.n := ‹perm.length = R.graph.n›
      sep_step from (a, R, e.1, perm, e.2, outCap) -- endOut := hitP(...)
      sep_apply htbl_rejoin
      sep_apply (show Assn.block scratch (rowIsoScratch a rN) *
          Assn.list (scratch + rowIsoScratch a rN) perm *
          Assn.block (scratch + rowIsoScratch a rN + rN) (rN + rN) ≤
          Assn.block scratch (tableLookupScratch a rN) by
        rw [tableLookupScratch_split]
        exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hperm_len)) le_rfl)
      wr_set W₁ := e.2.pullback R e.1 perm
      have hW1_pos : 0 < W₁.encode.length := rowWitness_encode_length_pos W₁
      sep_step -- return endOut
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ rPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ scratch) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (some W₁)) le_rfl)
      dsimp only
      sep_entail
      all_goals
        try exact ⟨e, he_mem, perm, hiso_t, rfl⟩
        try exact ⟨fun _ => by wr_omega, fun _ => rfl⟩
        try (have hhit_le := tableLookup_hit_cost_le hR heR he_mem hbrLen htrLen hjeLen hiso_t hperm_len
             have hmulZ : (tableLookupMaxPer a R entries : ℤ) ≤
                 ((entries.length : ℤ) - (idx : ℤ)) * (tableLookupMaxPer a R entries : ℤ) := by wr_nlinarith
             unfold tableLookupHitCost; wr_omega)
    · have hperm_len : perm.length = R.graph.n := ‹perm.length = R.graph.n›
      have hchk_f : rowIsoCheck a R e.1 = false := by
        cases h : rowIsoCheck a R e.1
        · rfl
        · exfalso
          have hne : ok ≠ 1 := ‹ok ≠ 1›
          have hok : ok = if rowIsoCheck a R e.1 then 1 else 0 := ‹ok = _›
          simp [h] at hok; exact hne hok
      have he_lbl : (srcEntryRow (Sum.inr e)).labels.length = (srcEntryRow (Sum.inr e)).graph.n := heR.2.1
      have he_nW : (srcEntryRow (Sum.inr e)).graph.n + 2 < 2 ^ w := heNW
      have he_mW : (srcEntryRow (Sum.inr e)).graph.m + 2 < 2 ^ w := heMW
      have he_wW : tblPtr + folioTableOff entries idx + (srcEntryWords (Sum.inr e)).length < 2 ^ w := by
        simp only [srcEntryWords]; wr_omega
      sep_step from (Sum.inr e : ConcreteRow ⊕ (ConcreteRow × RowWitness)) -- pos := skipEntryP(1, pos)
      have hpos_eq : pos = tblPtr + folioTableOff entries idx + (srcEntryWords (Sum.inr e)).length := ‹pos = _›
      sep_apply htbl_rejoin
      sep_apply (Assn.list_le_block hperm_len)
      sep_step -- idx := idx + 1
      all_goals
        try (rw [hpos_eq, folioTableOff_succ entries hidx_lt]
             dsimp only [e]; simp only [srcEntryWords, List.length_append]; wr_omega)
        try (intro k hk hklt
             by_cases hki : k = idx
             · subst hki; exact hchk_f
             · exact hinv_1 k hk (by wr_omega))
        try (have hmiss := tableLookup_miss_cost_le hR heR he_mem hbrLen htrLen
             have hskip_eq : skipSrcEntryCost (Sum.inr e) = 3 * rmSkipEncListsCost e.1.graph.n + 100 := rfl
             have hsk1 : rmSkipEncListsCost e.1.labels.length = rmSkipEncListsCost e.1.graph.n := by rw [heR.2.1]
             have hsk2 : rmSkipEncListsCost e.2.branches.length = rmSkipEncListsCost e.1.graph.n := by rw [hbrLen]
             have hsk3 : rmSkipEncListsCost e.2.branchTrees.length = rmSkipEncListsCost e.1.graph.n := by rw [htrLen]
             have hmulZ : ((entries.length : ℤ) - (idx : ℤ)) * (tableLookupMaxPer a R entries : ℤ) =
                 (tableLookupMaxPer a R entries : ℤ) +
                   ((entries.length : ℤ) - ((idx + 1 : ℕ) : ℤ)) * (tableLookupMaxPer a R entries : ℤ) := by
               push_cast; ring
             have hmissZ : (rowIsoCheckCost a R e.1 : ℤ) + (skipSrcEntryCost (Sum.inr e) : ℤ) + 150 ≤
                 (tableLookupMaxPer a R entries : ℤ) := by
               have h1 : rowIsoCheckCost a R e.1 + skipSrcEntryCost (Sum.inr e) + 150 ≤ tableLookupMaxPer a R entries := by
                 rw [hskip_eq]; rw [hsk1, hsk2, hsk3] at hmiss; wr_omega
               exact_mod_cast h1
             wr_omega)
  · have hidx_eq : idx = entries.length := by wr_omega
    subst hidx_eq
    sep_apply (tableLookupScratch_split a rN scratch).symm
    have hmiss : TableLookupResult a R entries none := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact hinv_1 k hk (by wr_omega)
    sep_step -- return outPtr
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ rPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ scratch) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (none : Option RowWitness)) le_rfl)
    dsimp only
    simp only [Assn.list_nil, List.length_nil, Nat.add_zero, Nat.sub_zero, Option.isSome_none,
      lt_self_iff_false, Bool.false_eq_true, iff_self, true_and]
    sep_entail
  · unfold tableLookupCost; simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; wr_omega

/-! ## Section 3: `scanRowInSrcProg` and `extractFolioVecProg` -/

/-- Encoded words of a source row collection (either `encodeConcreteRows` or `encodeFolioTable`). -/
def rowSrcWords : List ConcreteRow ⊕ List (ConcreteRow × RowWitness) → List ℕ
  | .inl rows => encodeConcreteRows rows
  | .inr entries => encodeFolioTable entries

/-- Row list of a source row collection. -/
def rowSrcRows : List ConcreteRow ⊕ List (ConcreteRow × RowWitness) → List ConcreteRow
  | .inl rows => rows
  | .inr entries => entries.map Prod.fst

/-- Mode bit (`0` for `encodeConcreteRows`, `1` for `encodeFolioTable`). -/
def rowSrcMode : List ConcreteRow ⊕ List (ConcreteRow × RowWitness) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Offset of entry `j` inside `rowSrcWords src`. -/
def rowSrcOff : List ConcreteRow ⊕ List (ConcreteRow × RowWitness) → ℕ → ℕ
  | .inl rs, j => concreteRowsOff rs j
  | .inr es, j => folioTableOff es j

/-- Entry `j` of a source collection. -/
def rowSrcEntry : (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) →
    (j : ℕ) → j < (rowSrcRows src).length → ConcreteRow ⊕ (ConcreteRow × RowWitness)
  | .inl rs, j, hj => .inl (rs[j]'hj)
  | .inr es, j, hj => .inr (es[j]'(by simpa [rowSrcRows] using hj))

private lemma concreteRows_split (rows : List ConcreteRow) {j : ℕ} (hj : j < rows.length) :
    encodeConcreteRows rows =
      (rows.length :: (rows.take j).flatMap ConcreteRow.encode) ++
      (rows[j]'hj).encode ++
      ((rows.drop (j + 1)).flatMap ConcreteRow.encode) := by
  have hsplit : rows = rows.take j ++ (rows[j]'hj) :: rows.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j rows]
    congr 1; exact List.drop_eq_getElem_cons hj
  unfold encodeConcreteRows
  simp only [List.cons_append, List.append_assoc]
  congr 1
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons]

private lemma rowSrc_split (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness))
    {j : ℕ} (hj : j < (rowSrcRows src).length) :
    ∃ sPre sSuf : List ℕ,
      sPre.length = rowSrcOff src j ∧
      rowSrcWords src = sPre ++ srcEntryWords (rowSrcEntry src j hj) ++ sSuf ∧
      rowSrcOff src (j + 1) = rowSrcOff src j + (srcEntryWords (rowSrcEntry src j hj)).length ∧
      srcEntryMode (rowSrcEntry src j hj) = rowSrcMode src ∧
      srcEntryRow (rowSrcEntry src j hj) = (rowSrcRows src)[j]'hj := by
  cases src with
  | inl rs =>
    refine ⟨rs.length :: (rs.take j).flatMap ConcreteRow.encode,
            (rs.drop (j + 1)).flatMap ConcreteRow.encode, ?_, ?_, ?_, rfl, rfl⟩
    · simp [rowSrcOff, concreteRowsOff]; wr_omega
    · exact concreteRows_split rs hj
    · exact concreteRowsOff_succ rs hj
  | inr es =>
    have hj' : j < es.length := by simpa [rowSrcRows] using hj
    refine ⟨es.length :: (es.take j).flatMap (fun p => p.1.encode ++ p.2.encode),
            (es.drop (j + 1)).flatMap (fun p => p.1.encode ++ p.2.encode), ?_, ?_, ?_, rfl, ?_⟩
    · simp [rowSrcOff, folioTableOff]; wr_omega
    · simpa [rowSrcWords, srcEntryWords, rowSrcEntry, List.append_assoc] using folioTable_split es hj'
    · simp only [rowSrcOff, srcEntryWords, rowSrcEntry, List.length_append]
      rw [folioTableOff_succ es hj']; wr_omega
    · simp [srcEntryRow, rowSrcEntry, rowSrcRows]

/-- Scans `srcPtr` for a row isomorphic to `R` (at `rPtr`), returning `1` on hit or `0` on miss. -/
wram_def scanRowInSrcProg (isoP skipEntryP : ℕ) (a, rPtr, srcMode, srcPtr, isoScr, permBuf) {
  cnt := mem[srcPtr]
  sPos := srcPtr + 1
  j := 0
  while j < cnt {
    ok := isoP(a, rPtr, sPos, isoScr, permBuf)
    if ok == 1 {
      return 1
    } else {
      sPos := skipEntryP(srcMode, sPos)
      j := j + 1
    }
  }
  return 0
}

def scanRowInSrcSpec (w : ℕ) :
    Spec (ℕ × ConcreteRow × (List ConcreteRow ⊕ List (ConcreteRow × RowWitness))) where
  pre := fun (a, R, src) args => ⨆ (rPtr : ℕ) (srcPtr : ℕ) (isoScr : ℕ) (permBuf : ℕ),
    ⌜args = [a, rPtr, rowSrcMode src, srcPtr, isoScr, permBuf] ∧
      R.IsValid a ∧
      (∀ Rj ∈ rowSrcRows src, Rj.IsValid a ∧ Rj.graph.n + 2 < 2 ^ w ∧ Rj.graph.m + 2 < 2 ^ w) ∧
      (match src with
       | .inl _ => True
       | .inr entries => ∀ e ∈ entries, e.2.branches.length = e.1.graph.n ∧
           e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
      rPtr + R.encode.length < 2 ^ w ∧
      srcPtr + (rowSrcWords src).length < 2 ^ w ∧
      isoScr + rowIsoScratch a R.graph.n < 2 ^ w ∧
      permBuf + R.graph.n < 2 ^ w ∧
      (rowSrcRows src).length + 2 < 2 ^ w ∧
      R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list rPtr R.encode *
    Assn.list srcPtr (rowSrcWords src) *
    Assn.block isoScr (rowIsoScratch a R.graph.n) *
    Assn.block permBuf R.graph.n
  post := fun (a, R, src) args res => ⨆ (rPtr : ℕ) (srcPtr : ℕ) (isoScr : ℕ) (permBuf : ℕ),
    ⌜args = [a, rPtr, rowSrcMode src, srcPtr, isoScr, permBuf] ∧
      res = if (rowSrcRows src).any (rowIsoCheck a R) then 1 else 0⌝ *
    Assn.list rPtr R.encode *
    Assn.list srcPtr (rowSrcWords src) *
    Assn.block isoScr (rowIsoScratch a R.graph.n) *
    Assn.block permBuf R.graph.n

def scanRowInSrcPerSrc (a : ℕ) (R : ConcreteRow)
    (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) : ℕ :=
  let rows := rowSrcRows src
  let maxRowN := rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n
  let maxRowM := rows.foldl (fun acc Rj => max acc Rj.graph.m) R.graph.m
  (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
  (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
  20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) +
  3 * rmSkipEncListsCost maxRowN + 500

def scanRowInSrcCost (a : ℕ) (R : ConcreteRow)
    (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) : ℕ :=
  (rowSrcRows src).length * scanRowInSrcPerSrc a R src + 120

private lemma scanRowInSrc_step_cost_le {a : ℕ} {R : ConcreteRow}
    {src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)}
    {ent : ConcreteRow ⊕ (ConcreteRow × RowWitness)} {Rj : ConcreteRow}
    (hR : R.IsValid a) (hRjV : Rj.IsValid a) (hRj_mem : Rj ∈ rowSrcRows src)
    (hrow_eq : srcEntryRow ent = Rj) :
    rowIsoCheckCost a R Rj + skipSrcEntryCost ent + 50 ≤ scanRowInSrcPerSrc a R src := by
  unfold scanRowInSrcPerSrc; dsimp only
  wr_set rows := rowSrcRows src
  wr_set maxRowN := rows.foldl (fun acc r => max acc r.graph.n) R.graph.n
  wr_set maxRowM := rows.foldl (fun acc r => max acc r.graph.m) R.graph.m
  have hRN_le : R.graph.n ≤ maxRowN := foldl_max_ge (fun r : ConcreteRow => r.graph.n) rows R.graph.n
  have hRM_le : R.graph.m ≤ maxRowM := foldl_max_ge (fun r : ConcreteRow => r.graph.m) rows R.graph.m
  have hRjN_le : Rj.graph.n ≤ maxRowN := foldl_max_mem (fun r : ConcreteRow => r.graph.n) hRj_mem R.graph.n
  have hRjM_le : Rj.graph.m ≤ maxRowM := foldl_max_mem (fun r : ConcreteRow => r.graph.m) hRj_mem R.graph.m
  have hiso_cost_le : rowIsoCheckCost a R Rj ≤
      (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
      (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
      20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) + 200 := by
    unfold rowIsoCheckCost fillAdjMatCost fillLabelOfNameCost; dsimp only
    have h1 : R.graph.n * R.graph.n ≤ maxRowN * maxRowN := Nat.mul_le_mul hRN_le hRN_le
    have h2 : Rj.graph.n * Rj.graph.n ≤ maxRowN * maxRowN := Nat.mul_le_mul hRjN_le hRjN_le
    have h3 := encLists_labels_len_le hR
    have h4 := encLists_labels_len_le hRjV
    wr_omega
  have hskip_le : skipSrcEntryCost ent ≤ 3 * rmSkipEncListsCost maxRowN + 100 := by
    unfold skipSrcEntryCost rmSkipEncListsCost
    have : (srcEntryRow ent).graph.n = Rj.graph.n := congrArg (fun r => r.graph.n) hrow_eq
    rw [this]; wr_omega
  wr_omega

set_option maxHeartbeats 800000 in
theorem scanRowInSrc_meets {w : ℕ} {prog : Program} {f isoP skipEntryP : ℕ}
    (hp : prog.procs[f]? = some (scanRowInSrcProg isoP skipEntryP))
    (hiso : Meets w prog isoP ((rowIsoCheckSpec w).withCost fun x _ => rowIsoCheckCost x.1 x.2.1 x.2.2))
    (hskipE : Meets w prog skipEntryP ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent)) :
    Meets w prog f ((scanRowInSrcSpec w).withCost fun x _ => scanRowInSrcCost x.1 x.2.1 x.2.2) := by
  sep_enter ⟨a, R, src⟩ with hR hsrcV hsrcW hrW hsrcPtrW hisoW hpermW hcntW hrNW hrMW haW
  wr_set rows := rowSrcRows src
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hsrc_pos : 0 < (rowSrcWords src).length := by
    cases src <;> simp [rowSrcWords, encodeConcreteRows, encodeFolioTable]
  have hsrc_get0 : (rowSrcWords src)[0]'hsrc_pos = rows.length := by
    cases src <;> simp [rowSrcWords, rows, rowSrcRows, encodeConcreteRows, encodeFolioTable]
  have hsrcOff0 : rowSrcOff src 0 = 1 := by
    cases src <;> simp [rowSrcOff, concreteRowsOff_zero, folioTableOff_zero]
  sep_step -- cnt := mem[srcPtr]
  have hcnt_eq : cnt = rows.length := by rw [‹cnt = _›]; exact hsrc_get0
  subst hcnt_eq
  sep_step -- sPos := srcPtr + 1
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let j := st.1; let ok_ := st.2
      ⟨[a, rPtr, rowSrcMode src, srcPtr, isoScr, permBuf, rows.length, srcPtr + rowSrcOff src j, j, ok_],
       j ≤ rows.length ∧ ∀ k (hk : k < rows.length), k < j → rowIsoCheck a R (rows[k]'hk) = false,
       (rows.length - j) * scanRowInSrcPerSrc a R src + 30,
       [Assn.list rPtr R.encode, Assn.list srcPtr (rowSrcWords src),
        Assn.block isoScr (rowIsoScratch a R.graph.n), Assn.block permBuf R.graph.n]⟩)
    (fun st => rows.length - st.1)
    from (0, 0)
    with ⟨j, ok_⟩
  · have hj_lt : j < rows.length := by wr_omega
    wr_set ent := rowSrcEntry src j hj_lt
    wr_set Rj := rows[j]'hj_lt
    obtain ⟨sPre, sSuf, hsPre_len, hsrc_eq, hoff_succ, hmode_eq, hrow_eq⟩ := rowSrc_split src hj_lt
    have hRj_mem : Rj ∈ rows := List.getElem_mem hj_lt
    obtain ⟨hRjV, hRjNW, hRjMW⟩ := hsrcV Rj hRj_mem
    have hstep_cost := scanRowInSrc_step_cost_le hR hRjV hRj_mem hrow_eq
    have hsrc_rejoin : Assn.list srcPtr sPre *
        Assn.list (srcPtr + rowSrcOff src j) (srcEntryWords ent) *
        Assn.list (srcPtr + rowSrcOff src j + (srcEntryWords ent).length) sSuf =
        Assn.list srcPtr (rowSrcWords src) := by
      rw [hsrc_eq, Assn.list_append, Assn.list_append, hsPre_len]
      simp only [List.length_append, hsPre_len, ← Nat.add_assoc]; rfl
    have hsrc_len_eq : (rowSrcWords src).length = rowSrcOff src j + (srcEntryWords ent).length + sSuf.length := by
      rw [hsrc_eq, List.length_append, List.length_append, hsPre_len]
    have hent_split : ∃ wTail : List ℕ, srcEntryWords ent = Rj.encode ++ wTail := by
      cases hent_def : ent with
      | inl r =>
        dsimp only [ent] at hent_def
        have hr : r = Rj := by rw [hent_def] at hrow_eq; exact hrow_eq
        exact ⟨[], by simp [srcEntryWords, hr]⟩
      | inr e =>
        dsimp only [ent] at hent_def
        have hr : e.1 = Rj := by rw [hent_def] at hrow_eq; exact hrow_eq
        exact ⟨e.2.encode, by simp [srcEntryWords, hr]⟩
    obtain ⟨wTail, hwTail_eq⟩ := hent_split
    have hent_rejoin : Assn.list (srcPtr + rowSrcOff src j) Rj.encode *
        Assn.list (srcPtr + rowSrcOff src j + Rj.encode.length) wTail =
        Assn.list (srcPtr + rowSrcOff src j) (srcEntryWords ent) := by
      rw [hwTail_eq, Assn.list_append]
    have hent_len : (srcEntryWords ent).length = Rj.encode.length + wTail.length := by
      rw [hwTail_eq, List.length_append]
    sep_apply hsrc_rejoin.symm
    sep_apply hent_rejoin.symm
    sep_step from (a, R, Rj) -- ok := isoP(...)
    sep_apply (Assn.list_le_block ‹perm.length = R.graph.n›)
    sep_apply hent_rejoin
    sep_step -- if ok == 1
    · sep_apply hsrc_rejoin
      have hchk_t : rowIsoCheck a R Rj = true := by
        cases h : rowIsoCheck a R Rj
        · exfalso
          have hok : ok = if rowIsoCheck a R Rj then 1 else 0 := ‹ok = _›
          have h1 : ok = 1 := ‹ok = 1›
          simp [h] at hok; wr_omega
        · rfl
      have hany_t : (rowSrcRows src).any (rowIsoCheck a R) = true := List.any_eq_true.mpr ⟨Rj, hRj_mem, hchk_t⟩
      sep_step -- return 1
      have hmulZ : (scanRowInSrcPerSrc a R src : ℤ) ≤
          ((rows.length : ℤ) - (j : ℤ)) * (scanRowInSrcPerSrc a R src : ℤ) := by wr_nlinarith
      wr_omega
    · have hchk_f : rowIsoCheck a R Rj = false := by
        cases h : rowIsoCheck a R Rj
        · rfl
        · exfalso
          have hok : ok = if rowIsoCheck a R Rj then 1 else 0 := ‹ok = _›
          have hne : ok ≠ 1 := ‹ok ≠ 1›
          simp [h] at hok; exact hne hok
      have hwt_ent : match rowSrcEntry src j hj_lt with
          | .inl _ => True
          | .inr e => e.2.branches.length = e.1.graph.n ∧
              e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m := by
        cases src with
        | inl rs => simp [rowSrcEntry]
        | inr es =>
          simp only [rowSrcEntry]
          exact hsrcW _ (List.getElem_mem _)
      have hmode_sym : rowSrcMode src = srcEntryMode ent := hmode_eq.symm
      have hent_lbl : (srcEntryRow ent).labels.length = (srcEntryRow ent).graph.n := by rw [hrow_eq]; exact hRjV.2.1
      have hent_nW : (srcEntryRow ent).graph.n + 2 < 2 ^ w := by rw [hrow_eq]; exact hRjNW
      have hent_mW : (srcEntryRow ent).graph.m + 2 < 2 ^ w := by rw [hrow_eq]; exact hRjMW
      sep_step from ent -- sPos := skipEntryP(srcMode, sPos)
      have hsPos_eq : sPos = srcPtr + rowSrcOff src j + (srcEntryWords ent).length := ‹sPos = _›
      sep_apply hsrc_rejoin
      sep_step -- j := j + 1
      all_goals
        try (have hstep_costZ : (rowIsoCheckCost a R Rj : ℤ) + (skipSrcEntryCost ent : ℤ) + 50 ≤
                 (scanRowInSrcPerSrc a R src : ℤ) := by exact_mod_cast hstep_cost
             have hmulZ : ((rows.length : ℤ) - (j : ℤ)) * (scanRowInSrcPerSrc a R src : ℤ) =
                 (scanRowInSrcPerSrc a R src : ℤ) +
                   ((rows.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (scanRowInSrcPerSrc a R src : ℤ) := by
               push_cast; ring
             wr_omega)
        try (rw [hsPos_eq, hoff_succ]; dsimp only [ent]; wr_omega)
        try (intro k hk hklt
             by_cases hkj : k = j
             · subst hkj; exact hchk_f
             · exact hinv_1 k hk (by wr_omega))
  · have hj_eq : j = rows.length := by wr_omega
    subst hj_eq
    have hany_f : (rowSrcRows src).any (rowIsoCheck a R) = false := by
      cases h : (rowSrcRows src).any (rowIsoCheck a R)
      · rfl
      · exfalso
        obtain ⟨x, hx, hchk⟩ := List.any_eq_true.mp h
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have := hinv_1 k hk (by wr_omega)
        rw [this] at hchk; exact Bool.noConfusion hchk
    sep_step -- return 0
  · unfold scanRowInSrcCost; simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; dsimp only [rows]; wr_omega

/-- Scratch size needed by `extractFolioVecProg a d`: row buffer + `rowIsoScratch a (a + d)` + `(a + d)`. -/
def extractFolioVecScratch (a d : ℕ) : ℕ :=
  let K := a + d
  (2 + 2 * K * K + 1 + 2 * K + a) + rowIsoScratch a K + K

/-- Given `rowTable a d` (`numRows` canonical rows) and either `encodeConcreteRows rows`
(`srcMode = 0`) or `encodeFolioTable entries` (`srcMode = 1`) at `srcPtr`, fills `vecOut[0 .. numRows - 1]`
with `1` iff the `idx`-th canonical row is isomorphic to a row in `srcPtr`, else `0`. -/
wram_def extractFolioVecProg (specToRowP scanP : ℕ)
    (a, d, numRows, rowTblPtr, srcMode, srcPtr, vecOut, scratch) {
  K := a + d
  rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  rowBuf := scratch
  isoScr := rowBuf + rowBufLen
  permBuf := isoScr + K * K + K * K + a + a
  rPos := rowTblPtr
  idx := 0
  while idx < numRows {
    rPos := specToRowP(a, rPos, rowBuf)
    found := scanP(a, rowBuf, srcMode, srcPtr, isoScr, permBuf)
    mem[vecOut + idx] := found
    idx := idx + 1
  }
  return 0
}

/-- Canonical folio presence vector (`1` or `0` for each row of `allCanonicalRowSpecs a d`). -/
def folioPresenceVec (a d : ℕ) (rows : List ConcreteRow) : List ℕ :=
  (allCanonicalRowSpecs a d).map fun spec => if rows.any (rowIsoCheck a spec.toConcreteRow) then 1 else 0

theorem folioPresenceVec_length (a d : ℕ) (rows : List ConcreteRow) :
    (folioPresenceVec a d rows).length = (allCanonicalRowSpecs a d).length := by
  simp [folioPresenceVec]

def extractFolioVecSpec (w : ℕ) :
    Spec (ℕ × ℕ × (List ConcreteRow ⊕ List (ConcreteRow × RowWitness))) where
  pre := fun (a, d, src) args => ⨆ (rowTblPtr : ℕ) (srcPtr : ℕ) (vecOut : ℕ) (scratch : ℕ),
    ⌜args = [a, d, (allCanonicalRowSpecs a d).length, rowTblPtr, rowSrcMode src, srcPtr, vecOut, scratch] ∧
      (∀ R ∈ rowSrcRows src, R.IsValid a ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w) ∧
      (match src with
       | .inl _ => True
       | .inr entries => ∀ e ∈ entries, e.2.branches.length = e.1.graph.n ∧
           e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
      rowTblPtr + (rowTable a d).length < 2 ^ w ∧
      srcPtr + (rowSrcWords src).length < 2 ^ w ∧
      vecOut + (allCanonicalRowSpecs a d).length < 2 ^ w ∧
      scratch + extractFolioVecScratch a d < 2 ^ w ∧
      (allCanonicalRowSpecs a d).length + 2 < 2 ^ w ∧ (rowSrcRows src).length + 2 < 2 ^ w ∧
      2 * (a + d) * (a + d) + 4 < 2 ^ w ∧ a + d + 2 < 2 ^ w⌝ *
    Assn.list rowTblPtr (rowTable a d) *
    Assn.list srcPtr (rowSrcWords src) *
    Assn.block vecOut (allCanonicalRowSpecs a d).length *
    Assn.block scratch (extractFolioVecScratch a d)
  post := fun (a, d, src) args res => ⨆ (rowTblPtr : ℕ) (srcPtr : ℕ) (vecOut : ℕ) (scratch : ℕ),
    ⌜args = [a, d, (allCanonicalRowSpecs a d).length, rowTblPtr, rowSrcMode src, srcPtr, vecOut, scratch] ∧ res = 0⌝ *
    Assn.list rowTblPtr (rowTable a d) *
    Assn.list srcPtr (rowSrcWords src) *
    Assn.list vecOut (folioPresenceVec a d (rowSrcRows src)) *
    Assn.block scratch (extractFolioVecScratch a d)

def extractFolioVecCost (a d : ℕ) (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) : ℕ :=
  let K := a + d
  let rows := rowSrcRows src
  let maxRowN := rows.foldl (fun acc R => max acc R.graph.n) K
  let maxRowM := rows.foldl (fun acc R => max acc R.graph.m) (K * K)
  let perSrc :=
    (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
    (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost maxRowN + 500
  let perRow :=
    80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + rows.length * perSrc
  (allCanonicalRowSpecs a d).length * perRow + 200

private lemma rowSpec_m_le_sq {a d : ℕ} (spec : RowSpec a d) :
    spec.rEdges.length ≤ spec.rN * spec.rN := by
  have hcard : spec.rEdges.length = spec.rEdges.toFinset.card :=
    (List.toFinset_card_of_nodup spec.rEdges_nd).symm
  rw [hcard]
  have hsub : spec.rEdges.toFinset ⊆ Finset.range spec.rN ×ˢ Finset.range spec.rN := by
    intro p hp
    have hlt := spec.rEdges_lt p (List.mem_toFinset.mp hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_trans hlt.1 hlt.2), Finset.mem_range.mpr hlt.2⟩
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma rowSpec_toConcreteRow_encode_le {a d : ℕ} (spec : RowSpec a d) :
    spec.toConcreteRow.encode.length ≤ 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a := by
  have hK : spec.rN ≤ a + d := spec.rN_le
  have hm : spec.rEdges.length ≤ (a + d) * (a + d) :=
    le_trans (rowSpec_m_le_sq spec) (Nat.mul_le_mul hK hK)
  have hl : (encLists spec.toConcreteRow.labels).length ≤ 1 + spec.rN + a :=
    encLists_labels_len_le spec.toConcreteRow_isValid
  have hlen : spec.toConcreteRow.encode.length =
      2 + 2 * spec.rEdges.length + (encLists spec.toConcreteRow.labels).length := by
    have hg := graph_encode_len spec.toConcreteRow.graph
    unfold ConcreteRow.encode
    rw [List.length_append, hg]
    rfl
  have h2eq : 2 * (a + d) * (a + d) = 2 * ((a + d) * (a + d)) := by ring
  wr_omega

private lemma rowSpec_encodeFlat_len_le {a d : ℕ} (spec : RowSpec a d) :
    spec.encodeFlat.length ≤ 1 + 2 * (a + d) + a + 1 + 2 * (a + d) * (a + d) := by
  have hK : spec.rN ≤ a + d := spec.rN_le
  have hm : spec.rEdges.length ≤ (a + d) * (a + d) :=
    le_trans (rowSpec_m_le_sq spec) (Nat.mul_le_mul hK hK)
  have hsum_le : (spec.constituents.map List.length).sum ≤ a + d := by
    have hdisj_sum : ∀ k ≤ spec.rN,
        ((List.range k).map fun u => (spec.constituents.getD u []).length).sum =
        ((Finset.range k).biUnion fun u => (spec.constituents.getD u []).toFinset).card := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk_lt : k < spec.constituents.length := by rw [spec.constituents_len]; wr_omega
        have hk_mem : spec.constituents.getD k [] ∈ spec.constituents := by
          rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint]
        · rw [List.toFinset_card_of_nodup (spec.constituents_nd _ hk_mem)]; wr_omega
        · rw [Finset.disjoint_biUnion_right]
          intro u hu
          have hu_lt : u < k := Finset.mem_range.mp hu
          rw [Finset.disjoint_left]
          intro x hxk hxu
          exact spec.constituents_disj ⟨k, by wr_omega⟩ ⟨u, by wr_omega⟩
            (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega)
            (List.mem_toFinset.mp hxk) (List.mem_toFinset.mp hxu)
    have hsub : ((Finset.range spec.rN).biUnion fun u => (spec.constituents.getD u []).toFinset) ⊆ Finset.range (a + d) := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      have hu_lt : u < spec.constituents.length := by rw [spec.constituents_len]; exact Finset.mem_range.mp hu
      have hu_mem : spec.constituents.getD u [] ∈ spec.constituents := by
        rw [List.getD_eq_getElem _ _ hu_lt]; exact List.getElem_mem hu_lt
      exact Finset.mem_range.mpr (spec.constituents_lt _ hu_mem x (List.mem_toFinset.mp hxu))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hmap : spec.constituents.map List.length = (List.range spec.rN).map fun u => (spec.constituents.getD u []).length := by
      apply List.ext_getElem (by simp [spec.constituents_len])
      intro u hu _
      have hu' : u < spec.constituents.length := by simpa using hu
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hu']
    rw [hmap, hdisj_sum spec.rN le_rfl]; exact hcard
  have hfm : (spec.constituents.flatMap encList).length = spec.constituents.length + (spec.constituents.map List.length).sum := by
    induction spec.constituents with
    | nil => simp
    | cons l ls ih => simp [encList, ih]; wr_omega
  unfold RowSpec.encodeFlat encLists
  rw [List.length_append, List.length_cons, List.length_cons, hfm, spec.constituents_len]
  have heFlat : (spec.rEdges.flatMap fun e => [e.1, e.2]).length = 2 * spec.rEdges.length := by
    induction spec.rEdges with | nil => simp | cons _ t ih => simp [ih]; wr_omega
  have h2eq : 2 * (a + d) * (a + d) = 2 * ((a + d) * (a + d)) := by ring
  rw [heFlat]; wr_omega

private lemma rowTbl_split {a d : ℕ} (tbl : List (RowSpec a d)) {idx : ℕ} (hidx : idx < tbl.length) :
    tbl.flatMap RowSpec.encodeFlat =
      (tbl.take idx).flatMap RowSpec.encodeFlat ++
      (tbl[idx]'hidx).encodeFlat ++
      (tbl.drop (idx + 1)).flatMap RowSpec.encodeFlat := by
  have hsplit : tbl = tbl.take idx ++ (tbl[idx]'hidx) :: tbl.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx tbl]
    congr 1; exact List.drop_eq_getElem_cons hidx
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma extractFolioVecScratch_split (a d scratch : ℕ) :
    let K := a + d
    let rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
    Assn.block scratch (extractFolioVecScratch a d) =
      Assn.block scratch rowBufLen *
      Assn.block (scratch + rowBufLen) (rowIsoScratch a K) *
      Assn.block (scratch + rowBufLen + rowIsoScratch a K) K := by
  unfold extractFolioVecScratch
  dsimp only
  rw [Assn.block_add, Assn.block_add]
  congr 1; congr 1; wr_omega

private lemma foldl_max_mono {α : Type*} (f : α → ℕ) (xs : List α) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    xs.foldl (fun acc x => max acc (f x)) i₁ ≤ xs.foldl (fun acc x => max acc (f x)) i₂ := by
  induction xs generalizing i₁ i₂ with
  | nil => exact h
  | cons x t ih => exact ih (max_le_max_right (f x) h)

def extractFolioVecPerSrc (a d : ℕ) (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) : ℕ :=
  let K := a + d
  let rows := rowSrcRows src
  let maxRowN := rows.foldl (fun acc R => max acc R.graph.n) K
  let maxRowM := rows.foldl (fun acc R => max acc R.graph.m) (K * K)
  (20 * (maxRowN * maxRowN) + 80 * maxRowM + 100) * 2 +
  (20 * a + 50 * (maxRowN + a + 2) + 60 * maxRowN + 100) * 2 +
  20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
  3 * rmSkipEncListsCost maxRowN + 500

def extractFolioVecPerRow (a d : ℕ) (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) : ℕ :=
  let K := a + d
  80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + (rowSrcRows src).length * extractFolioVecPerSrc a d src

private lemma extractFolioVecCost_eq (a d : ℕ) (src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) :
    extractFolioVecCost a d src = (allCanonicalRowSpecs a d).length * extractFolioVecPerRow a d src + 200 := rfl

set_option maxHeartbeats 600000 in
private lemma scanRowInSrcCost_le_perSrc {a d : ℕ} {spec : RowSpec a d}
    {src : List ConcreteRow ⊕ List (ConcreteRow × RowWitness)} :
    scanRowInSrcCost a spec.toConcreteRow src ≤ (rowSrcRows src).length * extractFolioVecPerSrc a d src + 120 := by
  wr_set K := a + d
  wr_set rows := rowSrcRows src
  wr_set R := spec.toConcreteRow
  have hrN_le : R.graph.n ≤ K := spec.rN_le
  have hrM_le : R.graph.m ≤ K * K := le_trans (rowSpec_m_le_sq spec) (Nat.mul_le_mul hrN_le hrN_le)
  change rows.length *
      ((20 * (rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n *
              rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n) +
        80 * rows.foldl (fun acc Rj => max acc Rj.graph.m) R.graph.m + 100) * 2 +
       (20 * a + 50 * (rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n + a + 2) +
        60 * rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n + 100) * 2 +
       20 * R.graph.n + R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) +
       3 * rmSkipEncListsCost (rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n) + 500) + 120 ≤
    rows.length * extractFolioVecPerSrc a d src + 120
  refine Nat.add_le_add_right (Nat.mul_le_mul_left rows.length ?_) 120
  unfold extractFolioVecPerSrc; dsimp only
  wr_set mN := rows.foldl (fun acc Rj => max acc Rj.graph.n) R.graph.n
  wr_set mM := rows.foldl (fun acc Rj => max acc Rj.graph.m) R.graph.m
  wr_set maxRowN := rows.foldl (fun acc Rj => max acc Rj.graph.n) K
  wr_set maxRowM := rows.foldl (fun acc Rj => max acc Rj.graph.m) (K * K)
  have hN_le : mN ≤ maxRowN := foldl_max_mono (fun r : ConcreteRow => r.graph.n) rows hrN_le
  have hM_le : mM ≤ maxRowM := foldl_max_mono (fun r : ConcreteRow => r.graph.m) rows hrM_le
  have hsq : mN * mN ≤ maxRowN * maxRowN := Nat.mul_le_mul hN_le hN_le
  have hpow : R.graph.n ^ R.graph.n ≤ K ^ K := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · have : R.graph.n = 0 := by wr_omega
      rw [this, hK0]
    · exact le_trans (Nat.pow_le_pow_left hrN_le _) (Nat.pow_le_pow_right hKpos hrN_le)
  have hisop : isRowIsoPermCost a R.graph.n ≤ isRowIsoPermCost a K := by
    unfold isRowIsoPermCost; have := Nat.mul_le_mul hrN_le hrN_le; wr_omega
  have hodp : gfOdomNextCost R.graph.n ≤ gfOdomNextCost K := by unfold gfOdomNextCost; wr_omega
  have hmul_p : R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) ≤
      K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) := Nat.mul_le_mul hpow (by wr_omega)
  have hsk : rmSkipEncListsCost mN ≤ rmSkipEncListsCost maxRowN := by unfold rmSkipEncListsCost; wr_omega
  generalize mN * mN = s1 at hsq ⊢
  generalize maxRowN * maxRowN = s2 at hsq ⊢
  generalize R.graph.n ^ R.graph.n * (isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50) = p1 at hmul_p ⊢
  generalize K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) = p2 at hmul_p ⊢
  generalize rmSkipEncListsCost mN = k1 at hsk ⊢
  generalize rmSkipEncListsCost maxRowN = k2 at hsk ⊢
  wr_omega

set_option maxHeartbeats 800000 in
theorem extractFolioVec_meets {w : ℕ} {prog : Program} {f specToRowP scanP : ℕ}
    (hp : prog.procs[f]? = some (extractFolioVecProg specToRowP scanP))
    (hspec : Meets w prog specToRowP ((specToRowSpec w).withCost fun x _ => specToRowCost x.1.2))
    (hscan : Meets w prog scanP ((scanRowInSrcSpec w).withCost fun x _ => scanRowInSrcCost x.1 x.2.1 x.2.2)) :
    Meets w prog f ((extractFolioVecSpec w).withCost fun x _ => extractFolioVecCost x.1 x.2.1 x.2.2) := by
  sep_enter ⟨a, d, src⟩ with hsrcV hsrcW htblW hsrcPtrW hvecW hscrW htblLenW hsrcLenW hK2W hKW
  wr_set tbl := allCanonicalRowSpecs a d
  wr_set tblWords := rowTable a d
  wr_set rows := rowSrcRows src
  wr_set K := a + d
  wr_set rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hscr_exp : scratch + (rowBufLen + (K * K + K * K + a + a) + K) < 2 ^ w := by
    unfold extractFolioVecScratch rowIsoScratch at hscrW; exact hscrW
  have h2KK : 2 * (a + d) * (a + d) = 2 * ((a + d) * (a + d)) := by ring
  have h2Ksq : 2 * (a + d) * (a + d) < 2 ^ w := by dsimp only [K] at hK2W; wr_omega
  have hKsq : (a + d) * (a + d) < 2 ^ w := by rw [h2KK] at h2Ksq; wr_omega
  have hbuf1 : 2 + 2 * (a + d) * (a + d) < 2 ^ w := by dsimp only [rowBufLen, K] at hscr_exp; wr_omega
  have hbuf2 : 2 + 2 * (a + d) * (a + d) + 1 < 2 ^ w := by dsimp only [rowBufLen, K] at hscr_exp; wr_omega
  have hbuf3 : 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) < 2 ^ w := by dsimp only [rowBufLen, K] at hscr_exp; wr_omega
  have hbuf4 : 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a < 2 ^ w := by dsimp only [rowBufLen, K] at hscr_exp; wr_omega
  have hscrK1 : scratch + rowBufLen + (a + d) * (a + d) < 2 ^ w := by dsimp only [K] at hscr_exp; wr_omega
  have hscrK2 : scratch + rowBufLen + (a + d) * (a + d) + (a + d) * (a + d) < 2 ^ w := by dsimp only [K] at hscr_exp; wr_omega
  have hscrK3 : scratch + rowBufLen + (a + d) * (a + d) + (a + d) * (a + d) + a < 2 ^ w := by dsimp only [K] at hscr_exp; wr_omega
  have hscrK4 : scratch + rowBufLen + (a + d) * (a + d) + (a + d) * (a + d) + a + a < 2 ^ w := by dsimp only [K] at hscr_exp; wr_omega
  sep_apply (extractFolioVecScratch_split a d scratch)
  refine se_unpack_block (pre := [Assn.list rowTblPtr tblWords, Assn.list srcPtr (rowSrcWords src)])
    (post := [Assn.block scratch rowBufLen, Assn.block (scratch + rowBufLen) (rowIsoScratch a K),
      Assn.block (scratch + rowBufLen + rowIsoScratch a K) K]) fun vec0 hvec0 => ?_
  sep_step -- K := a + d
  sep_step -- rowBufLen := ...
  have hrbl_eq : rowBufLen_1 = rowBufLen := ‹rowBufLen_1 = _›
  subst hrbl_eq
  sep_step -- rowBuf := scratch
  sep_step -- isoScr := rowBuf + rowBufLen
  sep_step -- permBuf := isoScr + K*K + K*K + a + a
  have hperm_eq : permBuf = scratch + rowBufLen + rowIsoScratch a K := by
    rw [‹permBuf = _›]; unfold rowIsoScratch; dsimp only [K]; wr_omega
  subst hperm_eq
  sep_step -- rPos := rowTblPtr
  sep_step -- idx := 0
  sep_while
    (fun (st : ℕ × ℕ × List ℕ) =>
      let idx := st.1; let found_ := st.2.1; let vec := st.2.2
      ⟨[a, d, tbl.length, rowTblPtr, rowSrcMode src, srcPtr, vecOut, scratch,
        K, rowBufLen, scratch, scratch + rowBufLen, scratch + rowBufLen + rowIsoScratch a K,
        rowTblPtr + ((tbl.take idx).flatMap RowSpec.encodeFlat).length, idx, found_],
       idx ≤ tbl.length ∧ vec.length = tbl.length ∧
         (∀ k (hk : k < tbl.length), k < idx → vec.getD k 0 =
           if rows.any (rowIsoCheck a (tbl[k]'hk).toConcreteRow) then 1 else 0),
       (tbl.length - idx) * extractFolioVecPerRow a d src + 30,
       [Assn.list rowTblPtr tblWords, Assn.list srcPtr (rowSrcWords src),
        Assn.list vecOut vec,
        Assn.block scratch rowBufLen,
        Assn.block (scratch + rowBufLen) (rowIsoScratch a K),
        Assn.block (scratch + rowBufLen + rowIsoScratch a K) K]⟩)
    (fun st => tbl.length - st.1)
    from (0, 0, vec0)
    with ⟨idx, found_, vec⟩
  · have hidx_lt : idx < tbl.length := by wr_omega
    wr_set spec := tbl[idx]'hidx_lt
    wr_set R := spec.toConcreteRow
    have hR : R.IsValid a := spec.toConcreteRow_isValid
    have hrN_le : R.graph.n ≤ K := spec.rN_le
    have hrM_le : R.graph.m ≤ K * K := le_trans (rowSpec_m_le_sq spec) (Nat.mul_le_mul hrN_le hrN_le)
    have hR_enc_le : R.encode.length ≤ rowBufLen := rowSpec_toConcreteRow_encode_le spec
    have hsp_tbl := rowTbl_split tbl hidx_lt
    wr_set tPre := (tbl.take idx).flatMap RowSpec.encodeFlat
    wr_set tSuf := (tbl.drop (idx + 1)).flatMap RowSpec.encodeFlat
    have htbl_rejoin : Assn.list rowTblPtr tPre *
        Assn.list (rowTblPtr + tPre.length) spec.encodeFlat *
        Assn.list (rowTblPtr + tPre.length + spec.encodeFlat.length) tSuf =
        Assn.list rowTblPtr tblWords := by
      rw [show tblWords = tPre ++ spec.encodeFlat ++ tSuf from hsp_tbl,
        Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
    have htbl_len_eq : tblWords.length = tPre.length + spec.encodeFlat.length + tSuf.length := by
      rw [show tblWords = tPre ++ spec.encodeFlat ++ tSuf from hsp_tbl]; simp; wr_omega
    have hspec_m2 : spec.rEdges.length * 2 + 4 < 2 ^ w := by
      have : 2 * K * K = 2 * (K * K) := by ring
      have : spec.rEdges.length = R.graph.m := rfl
      wr_omega
    sep_apply htbl_rejoin.symm
    sep_step from ((⟨(a, d), spec⟩ : Σ p : ℕ × ℕ, RowSpec p.1 p.2), rowBufLen) -- rPos := specToRowP(...)
    sep_apply htbl_rejoin
    have htPre_next : ((tbl.take (idx + 1)).flatMap RowSpec.encodeFlat).length = tPre.length + spec.encodeFlat.length := by
      rw [List.take_succ_eq_append_getElem hidx_lt, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hiso_le : rowIsoScratch a R.graph.n ≤ rowIsoScratch a K := by
      unfold rowIsoScratch; have := Nat.mul_le_mul hrN_le hrN_le; wr_omega
    have hperm_R_W : scratch + rowBufLen + rowIsoScratch a K + R.graph.n < 2 ^ w := by
      unfold rowIsoScratch; wr_omega
    sep_apply (show Assn.block (scratch + rowBufLen) (rowIsoScratch a K) =
        Assn.block (scratch + rowBufLen) (rowIsoScratch a R.graph.n) *
        Assn.block (scratch + rowBufLen + rowIsoScratch a R.graph.n) (rowIsoScratch a K - rowIsoScratch a R.graph.n) by
      rw [← Assn.block_add, Nat.add_sub_cancel' hiso_le])
    sep_apply (show Assn.block (scratch + rowBufLen + rowIsoScratch a K) K =
        Assn.block (scratch + rowBufLen + rowIsoScratch a K) R.graph.n *
        Assn.block (scratch + rowBufLen + rowIsoScratch a K + R.graph.n) (K - R.graph.n) by
      rw [← Assn.block_add, Nat.add_sub_cancel' hrN_le])
    sep_step from (a, R, src) -- found := scanP(...)
    have hfound_eq : found = if rows.any (rowIsoCheck a R) then 1 else 0 := ‹found = _›
    sep_apply (show Assn.list scratch R.encode * Assn.block (scratch + R.encode.length) (rowBufLen - R.encode.length) ≤
        Assn.block scratch rowBufLen by
      calc Assn.list scratch R.encode * Assn.block (scratch + R.encode.length) (rowBufLen - R.encode.length)
          ≤ Assn.block scratch R.encode.length * Assn.block (scratch + R.encode.length) (rowBufLen - R.encode.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
        _ = Assn.block scratch rowBufLen := by rw [← Assn.block_add, Nat.add_sub_cancel' hR_enc_le])
    sep_apply (show Assn.block (scratch + rowBufLen) (rowIsoScratch a R.graph.n) *
        Assn.block (scratch + rowBufLen + rowIsoScratch a R.graph.n) (rowIsoScratch a K - rowIsoScratch a R.graph.n) =
        Assn.block (scratch + rowBufLen) (rowIsoScratch a K) by
      rw [← Assn.block_add, Nat.add_sub_cancel' hiso_le])
    sep_apply (show Assn.block (scratch + rowBufLen + rowIsoScratch a K) R.graph.n *
        Assn.block (scratch + rowBufLen + rowIsoScratch a K + R.graph.n) (K - R.graph.n) =
        Assn.block (scratch + rowBufLen + rowIsoScratch a K) K by
      rw [← Assn.block_add, Nat.add_sub_cancel' hrN_le])
    sep_step -- mem[vecOut + idx] := found
    sep_step -- idx := idx + 1
    all_goals
      try (have hspec_cost : specToRowCost spec ≤ 80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 200 := by
             unfold specToRowCost; have := rowSpec_encodeFlat_len_le spec; have := spec.rN_le; wr_omega
           have hscan_cost : scanRowInSrcCost a R src ≤ (rowSrcRows src).length * extractFolioVecPerSrc a d src + 120 :=
             scanRowInSrcCost_le_perSrc
           have hper_def : extractFolioVecPerRow a d src =
               80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + (rowSrcRows src).length * extractFolioVecPerSrc a d src := rfl
           have hmulZ : ((tbl.length : ℤ) - (idx : ℤ)) * (extractFolioVecPerRow a d src : ℤ) =
               (extractFolioVecPerRow a d src : ℤ) + ((tbl.length : ℤ) - ((idx + 1 : ℕ) : ℤ)) * (extractFolioVecPerRow a d src : ℤ) := by
             push_cast; ring
           push_cast at hmulZ ⊢; wr_omega)
      try (rw [‹rPos = _›, htPre_next]; wr_omega)
      try (intro k hk hklt
           by_cases hki : k = idx
           · subst hki
             rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self (by rw [List.length_set, hinv_1]; exact hidx_lt)]
             exact hfound_eq
           · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
               ← List.getD_eq_getElem _ 0 (by wr_omega)]
             exact hinv_2 k hk (by wr_omega))
  · have hvec_eq : vec = folioPresenceVec a d rows := by
      apply List.ext_getElem (by rw [folioPresenceVec_length]; exact hinv_1)
      intro k hk _
      have hk_tbl : k < tbl.length := by wr_omega
      simp only [folioPresenceVec, List.getElem_map]
      have h1 := hinv_2 k hk_tbl (by wr_omega)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h1
    sep_apply (congrArg (Assn.list vecOut) hvec_eq)
    sep_apply (extractFolioVecScratch_split a d scratch).symm
    sep_step -- return 0
    have hge0 : (0 : ℤ) ≤ ((tbl.length : ℤ) - (idx : ℤ)) * (extractFolioVecPerRow a d src : ℤ) := by wr_nlinarith
    wr_omega
  · rw [extractFolioVecCost_eq]; simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; dsimp only [tbl]; wr_omega

end MinorDecomp
