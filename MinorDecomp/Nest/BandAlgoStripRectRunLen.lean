/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueCrop
public import MinorDecomp.Nest.BandAlgoGlueCells
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The lengths of written paths and cells (`bandRectTxLen`, `bandRectCellsLen`)

The rectangle of a strip is computed from tables whose lengths the program does not get as
arguments: the words of the paths of the strip and the words of the cells of its drawing. Before
it lays out its work space, the program walks these words once and adds up the lengths it reads.

* `bandRectTxLen` returns the number of words of the first `r` paths of a written transaction,
  the leading count included.
* `bandRectCellsLen` returns the position after the words of `nc` written cells.

Both take time linear in the number of paths or cells. Nothing here depends on the band.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Walk the first `r` paths of the transaction written at `pL` and return the number of their
words, the leading count included. -/
wram_def bandRectTxLen (pL, r) {
  q := 1
  for k in 0 .. r {
    n1 := mem[pL + q]
    n2 := mem[pL + q + 1 + n1]
    q := q + 2 + n1 + n2
  }
  return q
}

/-- **The spec of `bandRectTxLen`.** The value is the list of paths `Ps` and the number `r` of
paths to walk. -/
def bandRectTxLenSpec (w : ℕ) : Spec (List Path × ℕ) where
  pre := fun (Ps, r) args =>
    ⨆ (pL : ℕ),
      ⌜args = [pL, r] ∧ r ≤ Ps.length ∧ pL + (Transaction.mk Ps).encode.length < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.list pL (Transaction.mk Ps).encode
  post := fun (Ps, r) args ret =>
    ⨆ (pL : ℕ),
      ⌜args = [pL, r] ∧ ret = 1 + ((Ps.take r).flatMap Path.encode).length⌝ *
      Assn.list pL (Transaction.mk Ps).encode

/-- Walk the `nc` cells written at `pR + start` and return the position after their words. -/
wram_def bandRectCellsLen (pR, start, nc) {
  s := start
  for k in 0 .. nc {
    a := mem[pR + s]
    s := s + 1 + a
    b := mem[pR + s]
    s := s + 1 + b
    c := mem[pR + s]
    s := s + 2 + c
  }
  return s
}

/-- **The spec of `bandRectCellsLen`.** The value is the list `enc` of words, the position
`start` of the first cell, and the cells. -/
def bandRectCellsLenSpec (w : ℕ) : Spec (List ℕ × ℕ × List Cell) where
  pre := fun (enc, start, cells) args =>
    ⨆ (pR : ℕ),
      ⌜args = [pR, start, cells.length] ∧ cells.flatMap Cell.encode <+: enc.drop start ∧
        pR + enc.length < 2 ^ w ∧ start + enc.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pR enc
  post := fun (enc, start, cells) args ret =>
    ⨆ (pR : ℕ),
      ⌜args = [pR, start, cells.length] ∧ ret = start + (cells.flatMap Cell.encode).length⌝ *
      Assn.list pR enc

end

set_option maxHeartbeats 800000 in
public theorem bandRectTxLen_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some bandRectTxLen) :
    Meets w p fn ((bandRectTxLenSpec w).withCost fun x _ => 50 * x.2 + 20) := by
  sep_enter x with hr hpL hw2
  rcases x with ⟨Ps, r⟩
  dsimp only at *
  wr_set E := (Transaction.mk Ps).encode with hE
  have hEL : E.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [hE, Transaction.encode, List.length_cons]; wr_omega
  sep_step
  sep_for (fun k (st : ℕ × ℕ) =>
    ⟨[pL, r, 1 + ((Ps.take k).flatMap Path.encode).length, k, st.1, st.2], k ≤ r,
     40 * (r - k) + 5, [Assn.list pL E]⟩)
    with ⟨n10, n20⟩
  · have hk : k < Ps.length := by wr_omega
    have hpre := glue_path_prefix hk
    obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields Ps[k]
    have h1 := glue_path_flatMap_take_succ Ps hk
    have h2 := glue_path_flatMap_take_le Ps (k + 1)
    have rd : ∀ (i j : ℕ) (hi : i < E.length), j < Ps[k].encode.length →
        i = 1 + ((Ps.take k).flatMap Path.encode).length + j → E[i] = Ps[k].encode.getD j 0 := by
      rintro i j hi hj rfl; rw [← List.getD_eq_getElem _ 0 hi]; exact glue_prefix_getD hpre hj
    sep_step
    have hn1' : n1 = Ps[k].verts.length := hn1.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst hn1'
    sep_step
    have hn2' : n2 = Ps[k].edges.length :=
      hn2.trans ((rd _ (1 + Ps[k].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
    subst hn2'
    sep_step
  · sep_run

set_option maxHeartbeats 800000 in
public theorem bandRectCellsLen_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some bandRectCellsLen) :
    Meets w p fn ((bandRectCellsLenSpec w).withCost fun x _ => 60 * x.2.2.length + 20) := by
  sep_enter x with hpre hpR hst hw2
  rcases x with ⟨enc, start, cells⟩
  dsimp only at *
  wr_set nc := cells.length with hnc
  wr_set tot := (cells.flatMap Cell.encode).length with htot
  have hencL : tot ≤ enc.length - start := by
    have := hpre.length_le; rwa [List.length_drop] at this
  sep_step
  sep_for (fun k (st : ℕ × ℕ × ℕ) =>
    ⟨[pR, start, nc, start + ((cells.take k).flatMap Cell.encode).length, k,
      st.1, st.2.1, st.2.2],
     k ≤ nc, 50 * (nc - k) + 5, [Assn.list pR enc]⟩)
    with ⟨a0, b0, c0⟩
  · have hk : k < nc := by wr_omega
    obtain ⟨e0, e1, e2, -, -, -, -⟩ := glueCell_encode_fields cells[k]
    have hcL := glueCell_encode_length cells[k]
    have hPs := glue_flatMap_encode_take_succ cells hk
    have hPk1 : ((cells.take (k + 1)).flatMap Cell.encode).length ≤ tot :=
      by rw [htot, ← List.take_append_drop (k + 1) cells, List.flatMap_append, List.length_append,
        List.take_append_drop]; wr_omega
    have hpre_c := glue_cell_prefix hpre hk
    have rd : ∀ (i j : ℕ) (hi : i < enc.length), j < cells[k].encode.length →
        i = start + ((cells.take k).flatMap Cell.encode).length + j →
        enc[i] = cells[k].encode.getD j 0 := by
      rintro i j hi hj rfl
      rw [← List.getD_eq_getElem _ 0 hi]; exact glue_prefix_getD hpre_c hj
    wr_set P := ((cells.take k).flatMap Cell.encode).length with hP
    have hin : start + P + cells[k].encode.length ≤ enc.length := by wr_omega
    sep_step
    have ha' : a = cells[k].ports.length := ha.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst ha'
    sep_step
    sep_step
    have hb' : ∀ h : s < enc.length, enc[s]'h = cells[k].verts.length := fun h =>
      (rd _ (1 + cells[k].ports.length) h (by wr_omega) (by wr_omega)).trans e1
    simp only [hb']
    sep_step
    sep_step
    have hc' : ∀ h : s_1 < enc.length, enc[s_1]'h = cells[k].edges.length := fun h =>
      (rd _ (2 + cells[k].ports.length + cells[k].verts.length) h (by wr_omega) (by wr_omega)).trans e2
    simp only [hc']
    sep_step
  · have hPn : ((cells.take nc).flatMap Cell.encode).length = tot := by simp [nc, tot]
    rw [hPn]
    sep_run

end MinorDecomp
