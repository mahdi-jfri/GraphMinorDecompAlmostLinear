module

public import MinorDecomp.Folio.GenericToTableRecon
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Chunk Step & Init Helpers for `GenericToTableAlgo` (`GenericToTableStep`)

Single-purpose procedures used by `GenericToTableAlgo`:
1. `genericToTableInitProg`: initializes `xIdx` and writes `0` at `tblOut`.
2. `genericToTableAppendProg`: appends one `(Rk.encode, Wk.encode)` pair to `tblOut`.
3. `genericToTableDedupAppendProg`: checks deduplication of `Rk` against `tblOut` via
   `rm_scanRowInSrc` and appends `(Rk, Wk)` iff not already present.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `genericToTableInitProg` -/

wram_def genericToTableInitProg (fillP initXP : ℕ) (a, gn, xPtr, tblOut, scratch) {
  x := fillP(scratch, gn, a)
  x := initXP(a, xPtr, scratch)
  mem[tblOut] := 0
  return 0
}

def genericToTableInitSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (gn, X, outCap) args =>
    ⨆ (xPtr : ℕ) (tblOut : ℕ) (scratch : ℕ),
    ⌜args = [X.length, gn, xPtr, tblOut, scratch] ∧
      (∀ v ∈ X, v < gn) ∧ 1 ≤ outCap ∧
      xPtr + X.length < 2 ^ w ∧ tblOut + outCap < 2 ^ w ∧
      scratch + gn < 2 ^ w ∧ X.length + 2 < 2 ^ w ∧ gn + 2 < 2 ^ w⌝ *
    Assn.list xPtr X *
    Assn.block tblOut outCap *
    Assn.block scratch gn
  post := fun (gn, X, outCap) args res =>
    ⨆ (xPtr : ℕ) (tblOut : ℕ) (scratch : ℕ),
    ⌜args = [X.length, gn, xPtr, tblOut, scratch] ∧ res = 0⌝ *
    Assn.list xPtr X *
    Assn.list tblOut (encodeFolioTable []) *
    Assn.block (tblOut + 1) (outCap - 1) *
    Assn.list scratch (initXIdxStep X gn X.length)

def genericToTableInitCost (a gn : ℕ) : ℕ :=
  14 * gn + initXIdxCost a + 45

theorem genericToTableInit_meets {w : ℕ} {prog : Program} {f fillP initXP : ℕ}
    (hp : prog.procs[f]? = some (genericToTableInitProg fillP initXP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hinitX : Meets w prog initXP ((initXIdxSpec w).withCost fun x _ => initXIdxCost x.2.length)) :
    Meets w prog f ((genericToTableInitSpec w).withCost fun x _ =>
      genericToTableInitCost x.2.1.length x.1) := by
  sep_enter ⟨gn, X, outCap⟩ with hX hcap hxW htblW hscrW haW hgnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.block tblOut outCap = Assn.block tblOut 1 * Assn.block (tblOut + 1) (outCap - 1) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list xPtr X, Assn.block tblOut 1, Assn.block (tblOut + 1) (outCap - 1)])
    (post := []) fun xi0 hxi0 => ?_
  simp only [List.cons_append, List.nil_append]
  refine se_unpack_block
    (pre := [Assn.list xPtr X])
    (post := [Assn.block (tblOut + 1) (outCap - 1), Assn.list scratch xi0]) fun th0 hth0 => ?_
  simp only [List.cons_append, List.nil_append]
  sep_step from (xi0, X.length) -- fillP(scratch, gn, a)
  sep_apply (show Assn.list scratch (List.replicate xi0.length X.length) =
      Assn.list scratch (List.replicate gn X.length) by rw [hxi0])
  sep_step from (gn, X) -- initXP(a, xPtr, scratch)
  sep_step -- mem[tblOut] := 0
  have hth0_eq : th0.set 0 0 = encodeFolioTable [] := by
    cases th0 with | nil => simp at hth0 | cons _ t => cases t with | nil => simp [encodeFolioTable] | cons _ _ => simp at hth0
  sep_apply (congrArg (Assn.list tblOut) hth0_eq)
  have hcr : (14 * xi0.length + 10 : ℤ) + (initXIdxCost X.length : ℤ) + 30 ≤
      (genericToTableInitCost X.length gn : ℤ) := by
    unfold genericToTableInitCost; rw [hxi0]; push_cast; wr_omega
  sep_step -- return 0

/-! ## Section 2: `genericToTableAppendProg` -/

wram_def genericToTableAppendProg (copyP : ℕ) (tblOut, tblPos, cnt, rowBuf, rowLen, cPos, wLen) {
  x := copyP(rowBuf, tblPos, rowLen)
  tblPos := tblPos + rowLen
  x := copyP(cPos, tblPos, wLen)
  tblPos := tblPos + wLen
  mem[tblOut] := cnt + 1
  return tblPos
}

def genericToTableAppendSpec (w : ℕ) :
    Spec (List (ConcreteRow × RowWitness) × ConcreteRow × RowWitness × ℕ) where
  pre := fun (acc, Rk, Wk, outCap) args =>
    ⨆ (tblOut : ℕ) (rowBuf : ℕ) (cPos : ℕ),
    ⌜args = [tblOut, tblOut + (encodeFolioTable acc).length, acc.length,
        rowBuf, Rk.encode.length, cPos, Wk.encode.length] ∧
      (encodeFolioTable (acc ++ [(Rk, Wk)])).length ≤ outCap ∧
      tblOut + outCap < 2 ^ w ∧
      rowBuf + Rk.encode.length < 2 ^ w ∧
      cPos + Wk.encode.length < 2 ^ w ∧
      acc.length + 2 < 2 ^ w ∧
      Rk.encode.length + 2 < 2 ^ w ∧ Wk.encode.length + 2 < 2 ^ w⌝ *
    Assn.list tblOut (encodeFolioTable acc) *
    Assn.block (tblOut + (encodeFolioTable acc).length) (outCap - (encodeFolioTable acc).length) *
    Assn.list rowBuf Rk.encode *
    Assn.list cPos Wk.encode
  post := fun (acc, Rk, Wk, outCap) args newTblPos =>
    ⨆ (tblOut : ℕ) (rowBuf : ℕ) (cPos : ℕ),
    ⌜args = [tblOut, tblOut + (encodeFolioTable acc).length, acc.length,
        rowBuf, Rk.encode.length, cPos, Wk.encode.length] ∧
      newTblPos = tblOut + (encodeFolioTable (acc ++ [(Rk, Wk)])).length⌝ *
    Assn.list tblOut (encodeFolioTable (acc ++ [(Rk, Wk)])) *
    Assn.block (tblOut + (encodeFolioTable (acc ++ [(Rk, Wk)])).length)
      (outCap - (encodeFolioTable (acc ++ [(Rk, Wk)])).length) *
    Assn.list rowBuf Rk.encode *
    Assn.list cPos Wk.encode

def genericToTableAppendCost (rowLen wLen : ℕ) : ℕ :=
  18 * rowLen + 18 * wLen + 70

theorem genericToTableAppend_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (genericToTableAppendProg copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)) :
    Meets w prog f ((genericToTableAppendSpec w).withCost fun x _ =>
      genericToTableAppendCost x.2.1.encode.length x.2.2.1.encode.length) := by
  sep_enter ⟨acc, Rk, Wk, outCap⟩ with hcap htblW hrW hcW hcntW hrLW hwLW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_app : (encodeFolioTable (acc ++ [(Rk, Wk)])).length =
      (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length := by
    simp [encodeFolioTable, List.flatMap_append]; wr_omega
  have hacc_pos : 0 < (encodeFolioTable acc).length := by simp [encodeFolioTable]
  sep_apply (show Assn.block (tblOut + (encodeFolioTable acc).length) (outCap - (encodeFolioTable acc).length) =
      Assn.block (tblOut + (encodeFolioTable acc).length) Rk.encode.length *
      Assn.block (tblOut + (encodeFolioTable acc).length + Rk.encode.length) Wk.encode.length *
      Assn.block (tblOut + (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length)
        (outCap - (encodeFolioTable (acc ++ [(Rk, Wk)])).length) by
    rw [show tblOut + (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length =
        (tblOut + (encodeFolioTable acc).length) + (Rk.encode.length + Wk.encode.length) by wr_omega,
      ← Assn.block_add, ← Assn.block_add]; congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list tblOut (encodeFolioTable acc)])
    (post := [Assn.block (tblOut + (encodeFolioTable acc).length + Rk.encode.length) Wk.encode.length,
      Assn.block (tblOut + (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length)
        (outCap - (encodeFolioTable (acc ++ [(Rk, Wk)])).length),
      Assn.list rowBuf Rk.encode, Assn.list cPos Wk.encode]) fun dR hdR => ?_
  simp only [List.cons_append, List.nil_append]
  refine se_unpack_block
    (pre := [Assn.list tblOut (encodeFolioTable acc), Assn.list (tblOut + (encodeFolioTable acc).length) dR])
    (post := [Assn.block (tblOut + (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length)
        (outCap - (encodeFolioTable (acc ++ [(Rk, Wk)])).length),
      Assn.list rowBuf Rk.encode, Assn.list cPos Wk.encode]) fun dW hdW => ?_
  simp only [List.cons_append, List.nil_append]
  have hdR_W : tblOut + (encodeFolioTable acc).length + dR.length < 2 ^ w := by wr_omega
  have hdW_W : tblOut + (encodeFolioTable acc).length + Rk.encode.length + dW.length < 2 ^ w := by wr_omega
  sep_step from (Rk.encode, dR) -- x := copyP(rowBuf, tblPos, rowLen)
  sep_step -- tblPos := tblPos + rowLen
  sep_step from (Wk.encode, dW) -- x := copyP(cPos, tblPos, wLen)
  sep_step -- tblPos := tblPos + wLen
  sep_step -- mem[tblOut] := cnt + 1
  sep_apply (show Assn.list tblOut ((encodeFolioTable acc).set 0 (acc.length + 1)) *
      Assn.list (tblOut + (encodeFolioTable acc).length) Rk.encode *
      Assn.list (tblOut + (encodeFolioTable acc).length + Rk.encode.length) Wk.encode =
      Assn.list tblOut (encodeFolioTable (acc ++ [(Rk, Wk)])) by
    have h1 : encodeFolioTable (acc ++ [(Rk, Wk)]) =
        ((encodeFolioTable acc).set 0 (acc.length + 1) ++ Rk.encode) ++ Wk.encode := by
      simp [encodeFolioTable, List.flatMap_append, List.cons_append, List.append_assoc]
    rw [h1, Assn.list_append, Assn.list_append, List.length_append, List.length_set, Nat.add_assoc])
  sep_apply (show Assn.block (tblOut + (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length)
        (outCap - (encodeFolioTable (acc ++ [(Rk, Wk)])).length) =
      Assn.block (tblOut + (encodeFolioTable (acc ++ [(Rk, Wk)])).length)
        (outCap - (encodeFolioTable (acc ++ [(Rk, Wk)])).length) by
    rw [henc_app]; congr 1; wr_omega)
  have hcr : (18 * Rk.encode.length + 12 : ℤ) + (18 * Wk.encode.length + 12 : ℤ) + 40 ≤
      (genericToTableAppendCost Rk.encode.length Wk.encode.length : ℤ) := by
    unfold genericToTableAppendCost; push_cast; wr_omega
  sep_step -- return tblPos

/-! ## Section 3: `genericToTableDedupAppendProg` -/

wram_def genericToTableDedupAppendProg (scanSrcP appP : ℕ)
    (a, rowBuf, rowLen, cPos, wLen, tblOut, tblPos, cnt, isoScr, permBuf) {
  dup := scanSrcP(a, rowBuf, 1, tblOut, isoScr, permBuf)
  if dup == 0 {
    tblPos := appP(tblOut, tblPos, cnt, rowBuf, rowLen, cPos, wLen)
    return tblPos
  } else {
    return tblPos
  }
}

def genericToTableDedupAppendSpec (w : ℕ) :
    Spec (ℕ × ℕ × List (ConcreteRow × RowWitness) × ConcreteRow × RowWitness × ℕ) where
  pre := fun (a, K, acc, Rk, Wk, outCap) args =>
    ⨆ (rowBuf : ℕ) (cPos : ℕ) (tblOut : ℕ) (isoScr : ℕ) (permBuf : ℕ),
    ⌜args = [a, rowBuf, Rk.encode.length, cPos, Wk.encode.length,
        tblOut, tblOut + (encodeFolioTable acc).length, acc.length, isoScr, permBuf] ∧
      Rk.IsValid a ∧ Rk.graph.n ≤ K ∧
      (∀ Rj ∈ rowSrcRows (.inr acc), Rj.IsValid a ∧ Rj.graph.n + 2 < 2 ^ w ∧ Rj.graph.m + 2 < 2 ^ w) ∧
      (∀ e ∈ acc, e.2.branches.length = e.1.graph.n ∧
        e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
      (encodeFolioTable (acc ++ [(Rk, Wk)])).length ≤ outCap ∧
      rowBuf + Rk.encode.length < 2 ^ w ∧
      cPos + Wk.encode.length < 2 ^ w ∧
      tblOut + outCap < 2 ^ w ∧
      isoScr + rowIsoScratch a K < 2 ^ w ∧
      permBuf + K < 2 ^ w ∧
      acc.length + 2 < 2 ^ w ∧ Rk.graph.n + 2 < 2 ^ w ∧ Rk.graph.m + 2 < 2 ^ w ∧
      Rk.encode.length + 2 < 2 ^ w ∧ Wk.encode.length + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list rowBuf Rk.encode *
    Assn.list cPos Wk.encode *
    Assn.list tblOut (encodeFolioTable acc) *
    Assn.block (tblOut + (encodeFolioTable acc).length) (outCap - (encodeFolioTable acc).length) *
    Assn.block isoScr (rowIsoScratch a K) *
    Assn.block permBuf K
  post := fun (a, K, acc, Rk, Wk, outCap) args newTblPos =>
    ⨆ (rowBuf : ℕ) (cPos : ℕ) (tblOut : ℕ) (isoScr : ℕ) (permBuf : ℕ),
    let acc' := if (acc.map Prod.fst).any (rowIsoCheck a Rk) then acc else acc ++ [(Rk, Wk)]
    ⌜args = [a, rowBuf, Rk.encode.length, cPos, Wk.encode.length,
        tblOut, tblOut + (encodeFolioTable acc).length, acc.length, isoScr, permBuf] ∧
      newTblPos = tblOut + (encodeFolioTable acc').length⌝ *
    Assn.list rowBuf Rk.encode *
    Assn.list cPos Wk.encode *
    Assn.list tblOut (encodeFolioTable acc') *
    Assn.block (tblOut + (encodeFolioTable acc').length) (outCap - (encodeFolioTable acc').length) *
    Assn.block isoScr (rowIsoScratch a K) *
    Assn.block permBuf K

def genericToTableDedupAppendCost (a : ℕ) (acc : List (ConcreteRow × RowWitness))
    (Rk : ConcreteRow) (Wk : RowWitness) : ℕ :=
  scanRowInSrcCost a Rk (.inr acc) + genericToTableAppendCost Rk.encode.length Wk.encode.length + 40

theorem genericToTableDedupAppend_meets {w : ℕ} {prog : Program} {f scanSrcP appP : ℕ}
    (hp : prog.procs[f]? = some (genericToTableDedupAppendProg scanSrcP appP))
    (hscan : Meets w prog scanSrcP ((scanRowInSrcSpec w).withCost fun x _ =>
      scanRowInSrcCost x.1 x.2.1 x.2.2))
    (happ : Meets w prog appP ((genericToTableAppendSpec w).withCost fun x _ =>
      genericToTableAppendCost x.2.1.encode.length x.2.2.1.encode.length)) :
    Meets w prog f ((genericToTableDedupAppendSpec w).withCost fun x _ =>
      genericToTableDedupAppendCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨a, K, acc, Rk, Wk, outCap⟩ with
    hRkV hRkN hsrcV hsrcW hcap hrW hcW htblW hisoW hpermW hcntW hrNW hrMW hrLW hwLW haW
  have hiso_le : rowIsoScratch a Rk.graph.n ≤ rowIsoScratch a K := by
    unfold rowIsoScratch; have := Nat.mul_le_mul hRkN hRkN; wr_omega
  have hacc_enc_le : (encodeFolioTable acc).length ≤ outCap := by
    have : (encodeFolioTable (acc ++ [(Rk, Wk)])).length =
        (encodeFolioTable acc).length + Rk.encode.length + Wk.encode.length := by
      simp [encodeFolioTable, List.flatMap_append]; wr_omega
    wr_omega
  sep_apply (show Assn.block isoScr (rowIsoScratch a K) =
      Assn.block isoScr (rowIsoScratch a Rk.graph.n) *
      Assn.block (isoScr + rowIsoScratch a Rk.graph.n) (rowIsoScratch a K - rowIsoScratch a Rk.graph.n) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hiso_le])
  sep_apply (show Assn.block permBuf K =
      Assn.block permBuf Rk.graph.n * Assn.block (permBuf + Rk.graph.n) (K - Rk.graph.n) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hRkN])
  have htbl_accW : tblOut + (encodeFolioTable acc).length < 2 ^ w := by wr_omega
  have htbl_srcW : tblOut + (rowSrcWords (Sum.inr acc)).length < 2 ^ w := htbl_accW
  have hiso_RkW : isoScr + rowIsoScratch a Rk.graph.n < 2 ^ w := by wr_omega
  have hperm_RkW : permBuf + Rk.graph.n < 2 ^ w := by wr_omega
  have hsrc_lenW : (rowSrcRows (.inr acc : List ConcreteRow ⊕ List (ConcreteRow × RowWitness))).length + 2 < 2 ^ w := by
    simp [rowSrcRows]; wr_omega
  sep_step from (a, Rk, (.inr acc : List ConcreteRow ⊕ List (ConcreteRow × RowWitness))) -- dup := scanSrcP(...)
  have hdup_eq : dup = if (rowSrcRows (.inr acc)).any (rowIsoCheck a Rk) then 1 else 0 := ‹_›
  sep_apply (show Assn.list tblOut (rowSrcWords (.inr acc)) = Assn.list tblOut (encodeFolioTable acc) from rfl)
  sep_apply (show Assn.block isoScr (rowIsoScratch a Rk.graph.n) *
      Assn.block (isoScr + rowIsoScratch a Rk.graph.n) (rowIsoScratch a K - rowIsoScratch a Rk.graph.n) =
      Assn.block isoScr (rowIsoScratch a K) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hiso_le])
  sep_apply (show Assn.block permBuf Rk.graph.n * Assn.block (permBuf + Rk.graph.n) (K - Rk.graph.n) =
      Assn.block permBuf K by
    rw [← Assn.block_add, Nat.add_sub_cancel' hRkN])
  have hcr : (scanRowInSrcCost a Rk (.inr acc) : ℤ) +
      (genericToTableAppendCost Rk.encode.length Wk.encode.length : ℤ) + 30 ≤
      (genericToTableDedupAppendCost a acc Rk Wk : ℤ) := by
    unfold genericToTableDedupAppendCost; push_cast; wr_omega
  sep_step -- if dup == 0
  · have hdupf : (acc.map Prod.fst).any (rowIsoCheck a Rk) = false := by
      cases h : (acc.map Prod.fst).any (rowIsoCheck a Rk)
      · rfl
      · exfalso; have h0 : dup = 0 := ‹dup = 0›
        rw [hdup_eq] at h0; simp [rowSrcRows, h] at h0
    sep_step from (acc, Rk, Wk, outCap) -- tblPos := appP(...)
    sep_step -- return tblPos
    simp only [hdupf, Bool.false_eq_true, ↓reduceIte]
    sep_entail
  · have hdupt : (acc.map Prod.fst).any (rowIsoCheck a Rk) = true := by
      cases h : (acc.map Prod.fst).any (rowIsoCheck a Rk)
      · exfalso; have hne : dup ≠ 0 := ‹dup ≠ 0›
        rw [hdup_eq] at hne; simp [rowSrcRows, h] at hne
      · rfl
    sep_step -- return tblPos
    simp only [hdupt, ↓reduceIte]
    sep_entail

end MinorDecomp
