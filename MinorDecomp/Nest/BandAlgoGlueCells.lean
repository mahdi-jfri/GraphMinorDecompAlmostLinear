/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueMap
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: the cells of a rendition

A rendition is written as words by `Rendition.encode`: its map, its outer flag, the number of
cells, each cell (`Cell.encode`: its terminals, vertices and edges, each with its length first, then
the flag of its face), and its centre. The modules read the cells as arrays: the face and the
number of terminals of each cell, the codes of its first three terminals (`cellPortCode`), and the
flat lists of the terminals, vertices and edges of all cells with their offsets (`csrListOffs`).
This file reads these arrays from the words.

1. `lcReadCells`: the faces, the numbers of terminals, and the three flat lists with their offsets,
   in one pass over the words of the cells. It copies each list with `layerCopyOff`
   (`"bl.copyOff"` of `bandLayersMod`).
2. `lcPortCodes`: the codes of the first three terminals of each cell, from the flat list of the
   terminals. It calls `lcPortCode` for one code.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## The words of the cells -/

public section

theorem glue_append_getElem? (A B : List ℕ) (i : ℕ) : (A ++ B)[A.length + i]? = B[i]? := by
  rw [List.getElem?_append_right (by wr_omega), Nat.add_sub_cancel_left]

theorem glue_append_drop (A B : List ℕ) (i : ℕ) : (A ++ B).drop (A.length + i) = B.drop i := by
  rw [List.drop_append, Nat.add_sub_cancel_left, List.drop_of_length_le (by wr_omega), List.nil_append]

/-- The words of a cell, field by field. -/
theorem glueCell_encode_eq (c : Cell) :
    c.encode = (c.ports.length :: c.ports) ++ ((c.verts.length :: c.verts) ++
      ((c.edges.length :: c.edges) ++ [c.face])) := by
  simp [Cell.encode, encList]

theorem glueCell_encode_length (c : Cell) :
    c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
  rw [glueCell_encode_eq]; simp; wr_omega

/-- The four length and face words of a cell, and its three lists. -/
theorem glueCell_encode_fields (c : Cell) :
    c.encode.getD 0 0 = c.ports.length ∧
      c.encode.getD (1 + c.ports.length) 0 = c.verts.length ∧
      c.encode.getD (2 + c.ports.length + c.verts.length) 0 = c.edges.length ∧
      c.encode.getD (3 + c.ports.length + c.verts.length + c.edges.length) 0 = c.face ∧
      (c.encode.drop 1).take c.ports.length = c.ports ∧
      (c.encode.drop (2 + c.ports.length)).take c.verts.length = c.verts ∧
      (c.encode.drop (3 + c.ports.length + c.verts.length)).take c.edges.length = c.edges := by
  have l1 : (c.ports.length :: c.ports).length = c.ports.length + 1 := rfl
  have l2 : (c.verts.length :: c.verts).length = c.verts.length + 1 := rfl
  have l3 : (c.edges.length :: c.edges).length = c.edges.length + 1 := rfl
  rw [glueCell_encode_eq]
  simp only [List.getD_eq_getElem?_getD]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 1 + c.ports.length = (c.ports.length :: c.ports).length + 0 by wr_omega,
      glue_append_getElem?]; rfl
  · rw [show 2 + c.ports.length + c.verts.length =
      (c.ports.length :: c.ports).length + ((c.verts.length :: c.verts).length + 0) by wr_omega,
      glue_append_getElem?, glue_append_getElem?]; rfl
  · rw [show 3 + c.ports.length + c.verts.length + c.edges.length =
      (c.ports.length :: c.ports).length + ((c.verts.length :: c.verts).length +
        ((c.edges.length :: c.edges).length + 0)) by wr_omega,
      glue_append_getElem?, glue_append_getElem?, glue_append_getElem?]; rfl
  · rw [List.cons_append, List.drop_one, List.tail_cons, List.take_left]
  · rw [show 2 + c.ports.length = (c.ports.length :: c.ports).length + 1 by wr_omega,
      glue_append_drop, List.cons_append, List.drop_one, List.tail_cons, List.take_left]
  · rw [show 3 + c.ports.length + c.verts.length =
      (c.ports.length :: c.ports).length + ((c.verts.length :: c.verts).length + 1) by wr_omega,
      glue_append_drop, glue_append_drop, List.cons_append, List.drop_one, List.tail_cons,
      List.take_left]

/-- A word of a list that starts at `s` in `enc`. -/
theorem glue_prefix_getD {L enc : List ℕ} {s : ℕ} (h : L <+: enc.drop s) {i : ℕ} (hi : i < L.length) :
    enc.getD (s + i) 0 = L.getD i 0 := by
  obtain ⟨t, ht⟩ := h
  simp only [List.getD_eq_getElem?_getD]
  rw [← List.getElem?_drop, ← ht, List.getElem?_append_left hi]

/-- A slice of a list that starts at `s` in `enc`. -/
theorem glue_prefix_slice {L enc : List ℕ} {s : ℕ} (h : L <+: enc.drop s) {i n : ℕ}
    (hin : i + n ≤ L.length) : (enc.drop (s + i)).take n = (L.drop i).take n := by
  obtain ⟨t, ht⟩ := h
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length (by wr_omega),
    List.take_append_of_le_length (by simp; wr_omega)]

/-- The words of cell `k` start after the words of the cells before it. -/
theorem glue_cell_prefix {cells : List Cell} {enc : List ℕ} {s : ℕ}
    (h : cells.flatMap Cell.encode <+: enc.drop s) {k : ℕ} (hk : k < cells.length) :
    (cells[k]).encode <+: enc.drop (s + ((cells.take k).flatMap Cell.encode).length) := by
  obtain ⟨t, ht⟩ := h
  have hsplit : cells.flatMap Cell.encode = (cells.take k).flatMap Cell.encode ++
      ((cells[k]).encode ++ (cells.drop (k + 1)).flatMap Cell.encode) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hk, ← List.flatMap_append,
      List.take_append_drop]
  rw [← List.drop_drop, ← ht, hsplit, List.append_assoc, List.drop_left]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

/-- The words of the first `k + 1` cells. -/
theorem glue_flatMap_encode_take_succ (cells : List Cell) {k : ℕ} (hk : k < cells.length) :
    ((cells.take (k + 1)).flatMap Cell.encode).length =
      ((cells.take k).flatMap Cell.encode).length + (cells[k]).encode.length := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  simp

/-- A flat list of the first `k` lists of `xss`, followed by zeros up to `cap`. -/
@[expose] def glueFlatPref (xss : List (List ℕ)) (cap k : ℕ) : List ℕ :=
  (xss.take k).flatten ++ List.replicate (cap - (xss.take k).flatten.length) 0

theorem glueFlat_take_length_le (xss : List (List ℕ)) (k : ℕ) :
    (xss.take k).flatten.length ≤ xss.flatten.length := by
  have hsp : xss.flatten = (xss.take k).flatten ++ (xss.drop k).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have := congrArg List.length hsp; simp only [List.length_append] at this; wr_omega

theorem glueFlat_take_succ (xss : List (List ℕ)) {k : ℕ} (hk : k < xss.length) :
    (xss.take (k + 1)).flatten = (xss.take k).flatten ++ xss[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]

/-- The copy of `X` after the first `|A|` words of `A` followed by zeros. -/
theorem glue_copy_after (A X : List ℕ) {r : ℕ} :
    (A ++ List.replicate r 0).take A.length ++ X ++ (A ++ List.replicate r 0).drop (A.length + X.length) =
      (A ++ X) ++ List.replicate (r - X.length) 0 := by
  rw [List.take_left, glue_append_drop, List.drop_replicate]

theorem glueFlatPref_succ (xss : List (List ℕ)) {cap k : ℕ} (hk : k < xss.length) :
    (glueFlatPref xss cap k).take (xss.take k).flatten.length ++ xss[k] ++
      (glueFlatPref xss cap k).drop ((xss.take k).flatten.length + xss[k].length) =
      glueFlatPref xss cap (k + 1) := by
  unfold glueFlatPref
  rw [glue_copy_after, glueFlat_take_succ xss hk, List.length_append, Nat.sub_sub]

theorem glueFlatPref_full (xss : List (List ℕ)) (cap : ℕ) :
    glueFlatPref xss cap xss.length =
      xss.flatten ++ List.replicate (cap - xss.flatten.length) 0 := by
  simp [glueFlatPref]

theorem glueFlatPref_length {xss : List (List ℕ)} {cap : ℕ} (h : xss.flatten.length ≤ cap)
    (k : ℕ) : (glueFlatPref xss cap k).length = cap := by
  have := glueFlat_take_length_le xss k
  simp only [glueFlatPref, List.length_append, List.length_replicate]; wr_omega

/-- The copy of list `k` of `xss` after the first `k` lists. -/
theorem glueFlatPref_copy (xss : List (List ℕ)) {cap k t : ℕ} {X : List ℕ} (hk : k < xss.length)
    (ht : t = (xss.take k).flatten.length) (hX : X = xss[k]) :
    (glueFlatPref xss cap k).take t ++ X ++ (glueFlatPref xss cap k).drop (t + X.length) =
      glueFlatPref xss cap (k + 1) := by
  subst ht hX; exact glueFlatPref_succ xss hk

theorem glueFlatPref_full_of (xss : List (List ℕ)) (cap : ℕ) {k : ℕ} (hk : k = xss.length) :
    glueFlatPref xss cap k = xss.flatten ++ List.replicate (cap - xss.flatten.length) 0 := by
  subst hk; exact glueFlatPref_full xss cap

theorem glueTabPref_set_of {cap k v : ℕ} (f : ℕ → ℕ) (hk : k < cap) (hv : v = f k) :
    (glueTabPref cap k f).set k v = glueTabPref cap (k + 1) f := by
  subst hv; exact glueTabPref_set f hk

theorem glueTabPref_self (k : ℕ) (f : ℕ → ℕ) : glueTabPref k k f = tab k f := by
  simp [glueTabPref]

/-- A table of the values of `f` on the cells is the list of these values. -/
theorem glue_tab_cells_eq (cells : List Cell) (f : Cell → ℕ) :
    tab cells.length (fun j => f (cells.getD j emptyCell)) = cells.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < cells.length := by simpa using h1
  simp [List.getElem?_eq_getElem hi]

/-- The offsets of the lists `xss` as a table. -/
theorem glue_tab_csrListOffs (xss : List (List ℕ)) :
    tab (xss.length + 1) (fun j => (xss.take j).flatten.length) = csrListOffs xss := by
  apply List.ext_getElem (by simp [csrListOffs])
  intro i h1 h2
  simp only [csrListOffs, List.getElem_ofFn, surf_getElem_tab]

end

/-! ## 1. `lcReadCells`: the cells as arrays -/

@[expose] public section

/-- Read the `nc` cells written from `start` on in the words at `pR` (`Cell.encode` of each cell
in turn). Write the number of terminals and the face of each cell to `pNp` and `pFace`, and the flat
lists of the terminals, vertices and edges with their offsets to `(pPF, pPO)`, `(pVF, pVO)` and
`(pEF, pEO)`. Return the position after the last cell. -/
wram_def lcReadCells (copyOff : ℕ) (pR, start, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO) {
  s := start
  tp := 0
  tv := 0
  te := 0
  for k in 0 .. nc {
    np := mem[pR + s]
    mem[pNp + k] := np
    mem[pPO + k] := tp
    r := copyOff(pR, s + 1, pPF, tp, np)
    tp := tp + np
    s := s + 1 + np
    nv := mem[pR + s]
    mem[pVO + k] := tv
    r := copyOff(pR, s + 1, pVF, tv, nv)
    tv := tv + nv
    s := s + 1 + nv
    ne := mem[pR + s]
    mem[pEO + k] := te
    r := copyOff(pR, s + 1, pEF, te, ne)
    te := te + ne
    s := s + 1 + ne
    f := mem[pR + s]
    mem[pFace + k] := f
    s := s + 1
  }
  mem[pPO + nc] := tp
  mem[pVO + nc] := tv
  mem[pEO + nc] := te
  return s
}

/-- Input of `lcReadCells`: the words `enc`, the position `start` of the first cell, the cells,
and the room `cap` of each flat list. -/
structure ReadCellsInput where
  enc : List ℕ
  start : ℕ
  cells : List Cell
  cap : ℕ

/-- The words of the cells of `x` start at `x.start`, and each flat list fits in `x.cap` words.
The post owns the arrays of the cells. -/
def lcReadCellsSpec (w : ℕ) : Spec ReadCellsInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    ⨆ (pR : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ)
      (pEO : ℕ),
      ⌜args = [pR, x.start, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO] ∧
        x.cells.flatMap Cell.encode <+: x.enc.drop x.start ∧
        ps.flatten.length ≤ x.cap ∧ vs.flatten.length ≤ x.cap ∧ es.flatten.length ≤ x.cap ∧
        pR + x.enc.length < 2 ^ w ∧ x.start + x.enc.length < 2 ^ w ∧
        pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + x.cap < 2 ^ w ∧ pVF + x.cap < 2 ^ w ∧ pEF + x.cap < 2 ^ w ∧
        pPO + nc + 1 < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pR x.enc * Assn.free pFace nc * Assn.free pNp nc *
      Assn.free pPF x.cap * Assn.free pPO (nc + 1) * Assn.free pVF x.cap *
      Assn.free pVO (nc + 1) * Assn.free pEF x.cap * Assn.free pEO (nc + 1)
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    ⨆ (pR : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ)
      (pEO : ℕ),
      ⌜args = [pR, x.start, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO] ∧
        ret = x.start + (x.cells.flatMap Cell.encode).length⌝ *
      Assn.list pR x.enc * Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (x.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es)

/-- Cost of `lcReadCells`: `O(|cells| + |words of the cells|)`. -/
def lcReadCellsCost (nc tot : ℕ) : ℕ := 300 * nc + 50 * tot + 80

end

set_option maxHeartbeats 4000000 in
public theorem lcReadCells_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lcReadCells copyOff))
    (hcp : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length) := by
  sep_enter x with hpre hcP hcV hcE hpR hst hpFa hpNp hpPF hpVF hpEF hpPO hpVO hpEO hw2
  rcases x with ⟨enc, start, cells, cap⟩
  dsimp only at *
  dsimp only [lcReadCellsCost]
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set vs := cells.map Cell.verts with hvs
  wr_set es := cells.map Cell.edges with hes
  have hpsL : ps.length = nc := by simp [ps, hnc]
  have hvsL : vs.length = nc := by simp [vs, hnc]
  have hesL : es.length = nc := by simp [es, hnc]
  wr_set tot := (cells.flatMap Cell.encode).length with htot
  have hencL : tot ≤ enc.length - start := by
    have := hpre.length_le; rwa [List.length_drop] at this
  sep_apply (show Assn.free pNp nc =
      Assn.list pNp (glueTabPref nc 0 fun j => (cells.getD j emptyCell).ports.length) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pFace nc =
      Assn.list pFace (glueTabPref nc 0 fun j => (cells.getD j emptyCell).face) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pPO (nc + 1) =
      Assn.list pPO (glueTabPref (nc + 1) 0 fun j => (ps.take j).flatten.length) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pVO (nc + 1) =
      Assn.list pVO (glueTabPref (nc + 1) 0 fun j => (vs.take j).flatten.length) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pEO (nc + 1) =
      Assn.list pEO (glueTabPref (nc + 1) 0 fun j => (es.take j).flatten.length) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pPF cap = Assn.list pPF (glueFlatPref ps cap 0) by
    simp [glueFlatPref]; rfl)
  sep_apply (show Assn.free pVF cap = Assn.list pVF (glueFlatPref vs cap 0) by
    simp [glueFlatPref]; rfl)
  sep_apply (show Assn.free pEF cap = Assn.list pEF (glueFlatPref es cap 0) by
    simp [glueFlatPref]; rfl)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pR, start, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO,
      start + ((cells.take k).flatMap Cell.encode).length, (ps.take k).flatten.length,
      (vs.take k).flatten.length, (es.take k).flatten.length, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     k ≤ nc, 250 * (nc - k) + 50 * (tot - ((cells.take k).flatMap Cell.encode).length) + 20,
     [Assn.list pR enc,
      Assn.list pFace (glueTabPref nc k fun j => (cells.getD j emptyCell).face),
      Assn.list pNp (glueTabPref nc k fun j => (cells.getD j emptyCell).ports.length),
      Assn.list pPF (glueFlatPref ps cap k),
      Assn.list pPO (glueTabPref (nc + 1) k fun j => (ps.take j).flatten.length),
      Assn.list pVF (glueFlatPref vs cap k),
      Assn.list pVO (glueTabPref (nc + 1) k fun j => (vs.take j).flatten.length),
      Assn.list pEF (glueFlatPref es cap k),
      Assn.list pEO (glueTabPref (nc + 1) k fun j => (es.take j).flatten.length)]⟩)
    with ⟨np0, r0, nv0, ne0, f0⟩
  · have hk : k < nc := by wr_omega
    obtain ⟨e0, e1, e2, e3, s1, s2, s3⟩ := glueCell_encode_fields cells[k]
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
    have sl : ∀ (i j n : ℕ), j + n ≤ cells[k].encode.length →
        i = start + ((cells.take k).flatMap Cell.encode).length + j →
        (enc.drop i).take n = (cells[k].encode.drop j).take n := by
      rintro i j n h rfl; exact glue_prefix_slice hpre_c h
    have hsNp := glueTabPref_set_of (fun j => (cells.getD j emptyCell).ports.length) hk
      (v := cells[k].ports.length) (by simp [List.getElem?_eq_getElem hk])
    have hsFa := glueTabPref_set_of (fun j => (cells.getD j emptyCell).face) hk
      (v := cells[k].face) (by simp [List.getElem?_eq_getElem hk])
    have hsPO := glueTabPref_set_of (fun j => (ps.take j).flatten.length)
      (show k < nc + 1 by wr_omega) (v := (ps.take k).flatten.length) rfl
    have hsVO := glueTabPref_set_of (fun j => (vs.take j).flatten.length)
      (show k < nc + 1 by wr_omega) (v := (vs.take k).flatten.length) rfl
    have hsEO := glueTabPref_set_of (fun j => (es.take j).flatten.length)
      (show k < nc + 1 by wr_omega) (v := (es.take k).flatten.length) rfl
    have hgP := glueFlat_take_succ ps (k := k) (by wr_omega)
    have hgV := glueFlat_take_succ vs (k := k) (by wr_omega)
    have hgE := glueFlat_take_succ es (k := k) (by wr_omega)
    have hpk : ps[k]'(by wr_omega) = cells[k].ports := by simp [ps]
    have hvk : vs[k]'(by wr_omega) = cells[k].verts := by simp [vs]
    have hek : es[k]'(by wr_omega) = cells[k].edges := by simp [es]
    rw [hpk] at hgP; rw [hvk] at hgV; rw [hek] at hgE
    have hgP1 := (congrArg List.length hgP).trans (List.length_append ..)
    have hgV1 := (congrArg List.length hgV).trans (List.length_append ..)
    have hgE1 := (congrArg List.length hgE).trans (List.length_append ..)
    have hgPc := (glueFlat_take_length_le ps (k + 1)).trans hcP
    have hgVc := (glueFlat_take_length_le vs (k + 1)).trans hcV
    have hgEc := (glueFlat_take_length_le es (k + 1)).trans hcE
    have hlPF := glueFlatPref_length hcP k
    have hlVF := glueFlatPref_length hcV k
    have hlEF := glueFlatPref_length hcE k
    have hlNp := glueTabPref_length (fun j => (cells.getD j emptyCell).ports.length) hk.le
    have hlFa := glueTabPref_length (fun j => (cells.getD j emptyCell).face) hk.le
    have hlPO := glueTabPref_length (fun j => (ps.take j).flatten.length) (show k ≤ nc + 1 by wr_omega)
    have hlVO := glueTabPref_length (fun j => (vs.take j).flatten.length) (show k ≤ nc + 1 by wr_omega)
    have hlEO := glueTabPref_length (fun j => (es.take j).flatten.length) (show k ≤ nc + 1 by wr_omega)
    wr_set P := ((cells.take k).flatMap Cell.encode).length with hP
    have hin : start + P + cells[k].encode.length ≤ enc.length := by wr_omega
    have hin2 : start + P + cells[k].encode.length < 2 ^ w := by wr_omega
    -- the terminals
    sep_step
    have hnp' : np = cells[k].ports.length := hnp.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst hnp'
    sep_step
    rw [hsNp]
    sep_step
    rw [hsPO]
    sep_step from (enc, start + P + 1, cells[k].ports.length, glueFlatPref ps cap k,
      (ps.take k).flatten.length)
    rw [sl (start + P + 1) 1 cells[k].ports.length (by wr_omega) rfl, s1,
      glueFlatPref_copy ps (by wr_omega) rfl hpk.symm]
    sep_step
    sep_step
    -- the vertices
    sep_step
    have hnv : ∀ h : s < enc.length, enc[s]'h = cells[k].verts.length := fun h =>
      (rd _ (1 + cells[k].ports.length) h (by wr_omega) (by wr_omega)).trans e1
    simp only [hnv]
    sep_step
    rw [hsVO]
    sep_step from (enc, s + 1, cells[k].verts.length, glueFlatPref vs cap k,
      (vs.take k).flatten.length)
    rw [sl (s + 1) (2 + cells[k].ports.length) cells[k].verts.length (by wr_omega) (by wr_omega), s2,
      glueFlatPref_copy vs (by wr_omega) rfl hvk.symm]
    sep_step
    sep_step
    -- the edges
    sep_step
    have hne : ∀ h : s_1 < enc.length, enc[s_1]'h = cells[k].edges.length := fun h =>
      (rd _ (2 + cells[k].ports.length + cells[k].verts.length) h (by wr_omega) (by wr_omega)).trans e2
    simp only [hne]
    sep_step
    rw [hsEO]
    sep_step from (enc, s_1 + 1, cells[k].edges.length, glueFlatPref es cap k,
      (es.take k).flatten.length)
    rw [sl (s_1 + 1) (3 + cells[k].ports.length + cells[k].verts.length) cells[k].edges.length
      (by wr_omega) (by wr_omega), s3, glueFlatPref_copy es (by wr_omega) rfl hek.symm]
    sep_step
    sep_step
    -- the face
    sep_step
    have hfa : ∀ h : s_2 < enc.length, enc[s_2]'h = cells[k].face := fun h =>
      (rd _ (3 + cells[k].ports.length + cells[k].verts.length + cells[k].edges.length) h
        (by wr_omega) (by wr_omega)).trans e3
    simp only [hfa]
    sep_step
    rw [hsFa]
    sep_step
  · have hlPO := glueTabPref_length (fun j => (ps.take j).flatten.length) (show nc ≤ nc + 1 by wr_omega)
    have hlVO := glueTabPref_length (fun j => (vs.take j).flatten.length) (show nc ≤ nc + 1 by wr_omega)
    have hlEO := glueTabPref_length (fun j => (es.take j).flatten.length) (show nc ≤ nc + 1 by wr_omega)
    have hOP : (glueTabPref (nc + 1) nc fun j => (ps.take j).flatten.length).set nc
        (ps.take nc).flatten.length = csrListOffs ps := by
      rw [glueTabPref_set _ (by wr_omega), glueTabPref_self, ← glue_tab_csrListOffs, hpsL]
    have hOV : (glueTabPref (nc + 1) nc fun j => (vs.take j).flatten.length).set nc
        (vs.take nc).flatten.length = csrListOffs vs := by
      rw [glueTabPref_set _ (by wr_omega), glueTabPref_self, ← glue_tab_csrListOffs, hvsL]
    have hOE : (glueTabPref (nc + 1) nc fun j => (es.take j).flatten.length).set nc
        (es.take nc).flatten.length = csrListOffs es := by
      rw [glueTabPref_set _ (by wr_omega), glueTabPref_self, ← glue_tab_csrListOffs, hesL]
    have hPn : ((cells.take nc).flatMap Cell.encode).length = tot := by simp [nc, tot]
    sep_step
    rw [hOP]
    sep_step
    rw [hOV]
    sep_step
    rw [hOE, glueTabPref_self, glueTabPref_self, glue_tab_cells_eq cells Cell.face,
      glue_tab_cells_eq cells (fun c => c.ports.length), glueFlatPref_full_of ps cap hpsL.symm,
      glueFlatPref_full_of vs cap hvsL.symm, glueFlatPref_full_of es cap hesL.symm, hPn]
    sep_run


/-! ## 2. `lcPortCodes`: the codes of the first three terminals -/

/-- The list `xss[k]` sits in the flat list of `xss` after the lists before it. -/
public theorem glue_flatten_slice (xss : List (List ℕ)) {k : ℕ} (hk : k < xss.length) (R : List ℕ) :
    ((xss.flatten ++ R).drop (xss.take k).flatten.length).take xss[k].length = xss[k] ∧
      (xss.take k).flatten.length + xss[k].length ≤ xss.flatten.length := by
  have hsp : xss.flatten = (xss.take k).flatten ++ (xss[k] ++ (xss.drop (k + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.drop_eq_getElem_cons hk, ← List.flatten_append,
      List.take_append_drop]
  constructor
  · rw [hsp, List.append_assoc, List.drop_left, List.append_assoc, List.take_left]
  · rw [hsp]; simp only [List.length_append]; wr_omega

/-- A word inside a slice. -/
public theorem glue_slice_getD {fl ports : List ℕ} {lo : ℕ} (h : (fl.drop lo).take ports.length = ports)
    {j : ℕ} (hj : j < ports.length) : fl.getD (lo + j) 0 = ports.getD j 0 := by
  conv_rhs => rw [← h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]

public theorem cellPortCode_eq (c : Cell) (j : ℕ) :
    cellPortCode c j = if j < c.ports.length then c.ports.getD j 0 + 1 else 0 := by
  unfold cellPortCode
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl

@[expose] public section

/-- The code of terminal `j` of a cell whose `np` terminals start at `lo` in the list at `pPF`: the
terminal plus one, or `0` when the cell has at most `j` terminals. -/
wram_def lcPortCode (pPF, lo, np, j) {
  c := 0
  if j < np {
    q := mem[pPF + lo + j]
    c := q + 1
  }
  return c
}

/-- The input is the list `fl` at `pPF`, the position `lo` of the terminals, the terminals, and `j`.
-/
def lcPortCodeSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (fl, lo, ports, j) args =>
    ⨆ (pPF : ℕ),
      ⌜args = [pPF, lo, ports.length, j] ∧ (fl.drop lo).take ports.length = ports ∧
        lo + ports.length ≤ fl.length ∧ (∀ a ∈ ports, a + 1 < 2 ^ w) ∧
        pPF + fl.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pPF fl
  post := fun (fl, lo, ports, j) args ret =>
    ⨆ (pPF : ℕ),
      ⌜args = [pPF, lo, ports.length, j] ∧
        ret = if j < ports.length then ports.getD j 0 + 1 else 0⌝ *
      Assn.list pPF fl

/-- Write the codes of the first three terminals of each of the `nc` cells, from the numbers of
terminals at `pNp` and the flat list of the terminals with its offsets at `pPF` and `pPO`, to `pC0`,
`pC1` and `pC2`. -/
wram_def lcPortCodes (portCode : ℕ) (pNp, pPF, pPO, nc, pC0, pC1, pC2) {
  for k in 0 .. nc {
    np := mem[pNp + k]
    lo := mem[pPO + k]
    c := portCode(pPF, lo, np, 0)
    mem[pC0 + k] := c
    c := portCode(pPF, lo, np, 1)
    mem[pC1 + k] := c
    c := portCode(pPF, lo, np, 2)
    mem[pC2 + k] := c
  }
  return 0
}

/-- The input is the cells and the room `cap` of the flat list of the terminals. The post owns the
codes `cellPortCode c j` of the cells `c`, for `j < 3`. -/
def lcPortCodesSpec (w : ℕ) : Spec (List Cell × ℕ) where
  pre := fun (cells, cap) args =>
    let nc := cells.length
    let ps := cells.map Cell.ports
    ⨆ (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ),
      ⌜args = [pNp, pPF, pPO, nc, pC0, pC1, pC2] ∧ ps.flatten.length ≤ cap ∧
        (∀ a ∈ ps.flatten, a + 1 < 2 ^ w) ∧
        pNp + nc < 2 ^ w ∧ pPF + cap < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pC0 + nc < 2 ^ w ∧ pC1 + nc < 2 ^ w ∧ pC2 + nc < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pNp (cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.free pC0 nc * Assn.free pC1 nc * Assn.free pC2 nc
  post := fun (cells, cap) args ret =>
    let nc := cells.length
    let ps := cells.map Cell.ports
    ⨆ (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ),
      ⌜args = [pNp, pPF, pPO, nc, pC0, pC1, pC2] ∧ ret = 0⌝ *
      Assn.list pNp (cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pC0 (cells.map fun c => cellPortCode c 0) *
      Assn.list pC1 (cells.map fun c => cellPortCode c 1) *
      Assn.list pC2 (cells.map fun c => cellPortCode c 2)

/-- Cost of `lcPortCodes`: `O(|cells| + 1)`. -/
def lcPortCodesCost (nc : ℕ) : ℕ := 200 * nc + 20

end

public theorem lcPortCode_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcPortCode) :
    Meets w p fn ((lcPortCodeSpec w).withCost fun _ _ => 25) := by
  sep_enter ⟨fl, lo, ports, j⟩ with hsl hlo hpw hpF hw1
  sep_step
  sep_step
  · have hv : ports.getD j 0 + 1 < 2 ^ w := by
      rw [List.getD_eq_getElem _ _ hcond]; exact hpw _ (List.getElem_mem hcond)
    sep_step
    sep_step
    have hq' : q = ports.getD j 0 := by
      rw [hq, ← List.getD_eq_getElem _ 0]; exact glue_slice_getD hsl hcond
    subst hq'
    sep_run
  · sep_run

public theorem lcPortCodes_meets {w : ℕ} {p : Program} {fn portCode : ℕ}
    (hp : p.procs[fn]? = some (lcPortCodes portCode))
    (hpc : Meets w p portCode ((lcPortCodeSpec w).withCost fun _ _ => 25)) :
    Meets w p fn ((lcPortCodesSpec w).withCost fun x _ => lcPortCodesCost x.1.length) := by
  sep_enter ⟨cells, cap⟩ with hcap hpw hpNp hpPF hpPO hpC0 hpC1 hpC2 hw2
  dsimp only [lcPortCodesCost]
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  have hpsL : ps.length = nc := by simp [ps, hnc]
  let g (j : ℕ) : ℕ → ℕ := fun k => cellPortCode (cells.getD k emptyCell) j
  sep_apply (show Assn.free pC0 nc = Assn.list pC0 (glueTabPref nc 0 (g 0)) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pC1 nc = Assn.list pC1 (glueTabPref nc 0 (g 1)) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pC2 nc = Assn.list pC2 (glueTabPref nc 0 (g 2)) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun k (st : ℕ × ℕ × ℕ) =>
    ⟨[pNp, pPF, pPO, nc, pC0, pC1, pC2, k, st.1, st.2.1, st.2.2],
     k ≤ nc, 190 * (nc - k) + 2,
     [Assn.list pNp (cells.map fun c => c.ports.length),
      Assn.list pPF (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0),
      Assn.list pPO (csrListOffs ps),
      Assn.list pC0 (glueTabPref nc k (g 0)), Assn.list pC1 (glueTabPref nc k (g 1)),
      Assn.list pC2 (glueTabPref nc k (g 2))]⟩)
    with ⟨np0, lo0, c0⟩
  · have hk : k < nc := by wr_omega
    have hlO : (csrListOffs ps).length = nc + 1 := by simp [csrListOffs, hpsL]
    have hlF : (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0).length = cap := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    sep_step
    rw [List.getElem_map] at hnp
    subst hnp
    sep_step
    have hlo' : lo = (ps.take k).flatten.length := by rw [hlo_1]; simp only [csrListOffs, List.getElem_ofFn]
    subst hlo'
    have hpk : ps[k]'(by wr_omega) = cells[k].ports := by simp [ps]
    obtain ⟨hsl, hsl2⟩ := glue_flatten_slice ps (k := k) (by wr_omega)
      (List.replicate (cap - ps.flatten.length) 0)
    rw [hpk] at hsl hsl2
    have hpw' : ∀ a ∈ cells[k].ports, a + 1 < 2 ^ w := fun a ha =>
      hpw a (List.mem_flatten.mpr ⟨_, List.getElem_mem (l := ps) (by wr_omega), hpk ▸ ha⟩)
    have hl0 := glueTabPref_length (g 0) hk.le
    have hl1 := glueTabPref_length (g 1) hk.le
    have hl2 := glueTabPref_length (g 2) hk.le
    have hs : ∀ j, (glueTabPref nc k (g j)).set k (cellPortCode cells[k] j) =
        glueTabPref nc (k + 1) (g j) := fun j =>
      glueTabPref_set_of (g j) hk (by
        show _ = cellPortCode (cells.getD k emptyCell) j; rw [List.getD_eq_getElem _ _ hk])
    sep_step from (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0,
      (ps.take k).flatten.length, cells[k].ports, 0)
    rw [← cellPortCode_eq] at hc
    subst hc
    sep_step
    rw [hs 0]
    sep_step from (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0,
      (ps.take k).flatten.length, cells[k].ports, 1)
    rw [← cellPortCode_eq] at hc
    subst hc
    sep_step
    rw [hs 1]
    sep_step from (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0,
      (ps.take k).flatten.length, cells[k].ports, 2)
    rw [← cellPortCode_eq] at hc
    subst hc
    sep_step
    rw [hs 2]
  · rw [glueTabPref_self, glueTabPref_self, glueTabPref_self,
      glue_tab_cells_eq cells (fun c => cellPortCode c 0), glue_tab_cells_eq cells (fun c => cellPortCode c 1),
      glue_tab_cells_eq cells (fun c => cellPortCode c 2)]
    sep_run

end MinorDecomp
