/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueOuter
public import MinorDecomp.Nest.BandAlgoRectMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: refinement metadata tables

After `"bandRefineCells"` builds `M' = refineOrdCellsDet M cells center` from a map of `F0` flags,
the band programs need three tables for the refined cells (`BandAlgoLetterCrossDet.lean`):
- `lcRefineFaceAs F0 M' cells center`
- `lcRefineFaceBs F0 M' cells center`
- a 10-word-per-cell chord table (`chordLookup10`) agreeing with `lcRefineChordFn F0 M' cells center`.

This file provides:
1. `lcWrite10`: writes 10 words at index `10 * k` of a chord table (reused across chord-table
   builders).
2. `lcRefineTabs`: one linear pass over the cells maintaining
   `base = lcRefineCellBase F0 cells center k`, writing `faceAs`, `faceBs`, and
   `lcRefineChordTabDet F0 M' cells center` in `O(|cells| + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure definitions and lookup correctness -/

/-- Step equation for `lcRefineCellBase`. -/
theorem lcRefineCellBase_zero (F0 : ℕ) (cells : List Cell) (center : ℕ) :
    lcRefineCellBase F0 cells center 0 = F0 := rfl

theorem lcRefineCellBase_succ (F0 : ℕ) (cells : List Cell) (center k : ℕ) :
    lcRefineCellBase F0 cells center (k + 1) =
      if k = center then lcRefineCellBase F0 cells center k
      else
        let len := (cells.getD k emptyCell).ports.length
        if len = 2 then lcRefineCellBase F0 cells center k + 4
        else if len = 3 then lcRefineCellBase F0 cells center k + 12
        else lcRefineCellBase F0 cells center k := by
  unfold lcRefineCellBase
  rw [List.range_succ, List.filter_append, List.foldl_append]
  by_cases h : k = center
  · simp [h]
  · simp [h]

/-- One 10-word chord table row for cell `c` refined at `base` (or untouched if `isCenter`). -/
@[expose] def lcRefineChordRow (M' : NodeMap) (c : Cell) (isCenter : Bool) (base : ℕ) : List ℕ :=
  if isCenter then [0, 0, 0, 0, c.face, c.face, c.face, c.face, c.face, c.face]
  else if c.ports.length = 2 then
    let u := M'.labN base - 1
    let p0 := c.ports.getD 0 0
    let p1 := c.ports.getD 1 0
    let ch01 := if p0 = u then base else base + 1
    let ch10 := if p1 = u then base else base + 1
    [2, p0, p1, 0, ch01, ch10, 0, 0, 0, 0]
  else if c.ports.length = 3 then
    let u := M'.labN (base + 2) - 1
    let v := M'.labN (base + 6) - 1
    let w := M'.labN (base + 10) - 1
    [3, u, v, w, base + 2, base + 3, base + 6, base + 7, base + 10, base + 11]
  else
    [0, 0, 0, 0, c.face, c.face, c.face, c.face, c.face, c.face]

theorem lcRefineChordRow_length (M' : NodeMap) (c : Cell) (isCenter : Bool) (base : ℕ) :
    (lcRefineChordRow M' c isCenter base).length = 10 := by
  unfold lcRefineChordRow
  split_ifs <;> rfl

/-- The flat `10 * cells.length`-word chord table built by `lcRefineTabs`. -/
@[expose] def lcRefineChordTabDet (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ) :
    List ℕ :=
  (List.range cells.length).flatMap fun k =>
    lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center))
      (lcRefineCellBase F0 cells center k)

theorem lcRefineChordTabDet_length (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ) :
    (lcRefineChordTabDet F0 M' cells center).length = 10 * cells.length := by
  unfold lcRefineChordTabDet
  rw [List.length_flatMap]
  have hmap : ((List.range cells.length).map fun k =>
      (lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center))
        (lcRefineCellBase F0 cells center k)).length) = List.replicate cells.length 10 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [lcRefineChordRow_length]
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

private theorem flatMap_const_len_getD {α : Type} (l : List α) (f : α → List ℕ) (c : ℕ)
    (hlen : ∀ x ∈ l, (f x).length = c) {k j : ℕ} (hk : k < l.length) (hj : j < c) :
    (l.flatMap f).getD (c * k + j) 0 = (f l[k]).getD j 0 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    have ha : (f a).length = c := hlen a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, (f x).length = c := fun x hx => hlen x (List.mem_cons_of_mem a hx)
    cases k with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    | succ k' =>
      have hk' : k' < as.length := by simpa using hk
      have hmul : c * (k' + 1) = c + c * k' := by rw [Nat.mul_succ]; wr_omega
      simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
      rw [show c * (k' + 1) + j = (f a).length + (c * k' + j) by wr_omega,
        List.getElem?_append_right (by wr_omega), Nat.add_sub_cancel_left]
      simpa [List.getD_eq_getElem?_getD] using ih has hk'

/-- Reading slot `j < 10` of cell `k` in `lcRefineChordTabDet` returns slot `j` of
`lcRefineChordRow`. -/
theorem lcRefineChordTabDet_slot (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ)
    {k j : ℕ} (hk : k < cells.length) (hj : j < 10) :
    (lcRefineChordTabDet F0 M' cells center).getD (10 * k + j) 0 =
      (lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center))
        (lcRefineCellBase F0 cells center k)).getD j 0 := by
  unfold lcRefineChordTabDet
  have h := flatMap_const_len_getD (List.range cells.length)
    (fun i => lcRefineChordRow M' (cells.getD i emptyCell) (decide (i = center))
      (lcRefineCellBase F0 cells center i)) 10
    (fun _ _ => lcRefineChordRow_length _ _ _ _) (by simp; exact hk) hj
  simpa using h

/-- **Chord table correctness (`lcRefineTabs`)**: on any non-center cell `k` and distinct terminals
`a ≠ b` (for 2-terminal cells, `a, b ∈ c.ports`; for 3-terminal cells, `a, b` among the three
distinct corner labels `[u, v, w]`; for other cells, all `a, b`), `chordLookup10` of
`lcRefineChordTabDet` equals `lcRefineChordFn`. -/
theorem lcRefineChordTabDet_lookup (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ)
    {k a b : ℕ} (hk : k < cells.length) (hnc : k ≠ center)
    (h2 : (cells.getD k emptyCell).ports.length = 2 →
      a ∈ (cells.getD k emptyCell).ports ∧ b ∈ (cells.getD k emptyCell).ports ∧ a ≠ b)
    (h3 : (cells.getD k emptyCell).ports.length = 3 →
      let base := lcRefineCellBase F0 cells center k
      let u := M'.labN (base + 2) - 1
      let v := M'.labN (base + 6) - 1
      let w := M'.labN (base + 10) - 1
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ (a = u ∨ a = v ∨ a = w) ∧ (b = u ∨ b = v ∨ b = w) ∧ a ≠ b) :
    chordLookup10 (lcRefineChordTabDet F0 M' cells center) k a b =
      lcRefineChordFn F0 M' cells center k a b := by
  unfold chordLookup10 lcRefineChordFn lcCellRefMeta
  dsimp only
  wr_set c := cells.getD k emptyCell
  wr_set base := lcRefineCellBase F0 cells center k
  have hslot : ∀ j < 10, (lcRefineChordTabDet F0 M' cells center).getD (10 * k + j) 0 =
      (lcRefineChordRow M' c false base).getD j 0 := fun j hj => by
    have := lcRefineChordTabDet_slot F0 M' cells center hk hj
    simpa [c, base, hnc] using this
  simp only [hslot 1 (by wr_omega), hslot 2 (by wr_omega), hslot 3 (by wr_omega),
    hslot 4 (by wr_omega), hslot 5 (by wr_omega), hslot 6 (by wr_omega), hslot 7 (by wr_omega),
    hslot 8 (by wr_omega), hslot 9 (by wr_omega)]
  by_cases hc2 : c.ports.length = 2
  · obtain ⟨ha, hb, hab⟩ := h2 hc2
    rcases List.length_eq_two.mp hc2 with ⟨p0, p1, hp⟩
    have hp0 : c.ports.getD 0 0 = p0 := by simp [hp]
    have hp1 : c.ports.getD 1 0 = p1 := by simp [hp]
    rw [hp] at ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have hrow : lcRefineChordRow M' c false base =
        [2, p0, p1, 0, if p0 = M'.labN base - 1 then base else base + 1,
          if p1 = M'.labN base - 1 then base else base + 1, 0, 0, 0, 0] := by
      unfold lcRefineChordRow; simp only [Bool.false_eq_true, ↓reduceIte, hc2, hp0, hp1]
    rw [hrow]; simp only [hc2, ↓reduceIte]
    change (if a = p0 ∧ b = p1 then if p0 = M'.labN base - 1 then base else base + 1
      else if a = p1 ∧ b = p0 then if p1 = M'.labN base - 1 then base else base + 1
      else if a = p1 ∧ b = 0 then 0 else if a = 0 ∧ b = p1 then 0
      else if a = 0 ∧ b = p0 then 0 else 0) =
      if a = M'.labN base - 1 then base else base + 1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp only [and_self, ↓reduceIte]
    · have hne : ¬ (a = b ∧ b = a) := fun h => hab h.1
      simp only [hne, and_self, ↓reduceIte]
    · exact absurd rfl hab
  · by_cases hc3 : c.ports.length = 3
    · obtain ⟨huv, hvw, hwu, ha, hb, hab⟩ := h3 hc3
      have hrow : lcRefineChordRow M' c false base =
          [3, M'.labN (base + 2) - 1, M'.labN (base + 6) - 1, M'.labN (base + 10) - 1,
            base + 2, base + 3, base + 6, base + 7, base + 10, base + 11] := by
        simp [lcRefineChordRow, hc3]
      rw [hrow]; simp only [hc3, ↓reduceIte]
      wr_set u := M'.labN (base + 2) - 1
      wr_set v := M'.labN (base + 6) - 1
      wr_set w := M'.labN (base + 10) - 1
      change (if a = u ∧ b = v then base + 2
        else if a = v ∧ b = u then base + 3
        else if a = v ∧ b = w then base + 6
        else if a = w ∧ b = v then base + 7
        else if a = w ∧ b = u then base + 10 else base + 11) =
        (if a = u then if b = v then base + 2 else base + 11
        else if a = v then if b = w then base + 6 else base + 3
        else if b = u then base + 10 else base + 7)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | simp [huv, hvw, hwu, huv.symm, hvw.symm, hwu.symm]
    · have hrow : lcRefineChordRow M' c false base =
          [0, 0, 0, 0, c.face, c.face, c.face, c.face, c.face, c.face] := by
        simp [lcRefineChordRow, hc2, hc3]
      rw [hrow]; simp only [hc2, hc3, ↓reduceIte]
      change (if a = 0 ∧ b = 0 then c.face else if a = 0 ∧ b = 0 then c.face
        else if a = 0 ∧ b = 0 then c.face else if a = 0 ∧ b = 0 then c.face
        else if a = 0 ∧ b = 0 then c.face else c.face) = c.face
      split_ifs <;> rfl

/-- Dropping the first 10 words shifts `chordLookup10` by `+ 1` (used for `cells_tr = dummy :: cells`). -/
theorem chordLookup10_drop10 (tb : List ℕ) (k a b : ℕ) :
    chordLookup10 (tb.drop 10) k a b = chordLookup10 tb (k + 1) a b := by
  have hget : ∀ j, (tb.drop 10).getD (10 * k + j) 0 = tb.getD (10 * (k + 1) + j) 0 := fun j => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; wr_omega
  unfold chordLookup10
  simp only [hget]

end

/-! ## 1. `lcWrite10`: write 10 words at `pBuf + off .. pBuf + off + 9` -/

@[expose] public section

/-- Write 10 words at `pBuf + off .. pBuf + off + 9`. -/
wram_def lcWrite10 (pBuf, off, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9) {
  mem[pBuf + (off + 0)] := w0
  mem[pBuf + (off + 1)] := w1
  mem[pBuf + (off + 2)] := w2
  mem[pBuf + (off + 3)] := w3
  mem[pBuf + (off + 4)] := w4
  mem[pBuf + (off + 5)] := w5
  mem[pBuf + (off + 6)] := w6
  mem[pBuf + (off + 7)] := w7
  mem[pBuf + (off + 8)] := w8
  mem[pBuf + (off + 9)] := w9
  return 0
}

/-- Input of `lcWrite10`: existing prefix `A`, remaining zero capacity `m ≥ 10`, and 10 words. -/
structure Write10Input where
  A : List ℕ
  m : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  w6 : ℕ
  w7 : ℕ
  w8 : ℕ
  w9 : ℕ

/-- The post appends `[w0, ..., w9]` after `A` inside the buffer. -/
def lcWrite10Spec (w : ℕ) : Spec Write10Input where
  pre := fun x args =>
    ⨆ (pBuf : ℕ),
      ⌜args = [pBuf, x.A.length, x.w0, x.w1, x.w2, x.w3, x.w4, x.w5, x.w6, x.w7, x.w8, x.w9] ∧
        10 ≤ x.m ∧ pBuf + x.A.length + x.m < 2 ^ w ∧
        x.w0 < 2 ^ w ∧ x.w1 < 2 ^ w ∧ x.w2 < 2 ^ w ∧ x.w3 < 2 ^ w ∧ x.w4 < 2 ^ w ∧
        x.w5 < 2 ^ w ∧ x.w6 < 2 ^ w ∧ x.w7 < 2 ^ w ∧ x.w8 < 2 ^ w ∧ x.w9 < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pBuf (x.A ++ List.replicate x.m 0)
  post := fun x args ret =>
    ⨆ (pBuf : ℕ),
      ⌜args = [pBuf, x.A.length, x.w0, x.w1, x.w2, x.w3, x.w4, x.w5, x.w6, x.w7, x.w8, x.w9] ∧
        ret = 0⌝ *
      Assn.list pBuf ((x.A ++ [x.w0, x.w1, x.w2, x.w3, x.w4, x.w5, x.w6, x.w7, x.w8, x.w9]) ++
        List.replicate (x.m - 10) 0)

/-- Cost of `lcWrite10`: `O(1)`. -/
def lcWrite10Cost : ℕ := 100

end

public theorem lcWrite10_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcWrite10) :
    Meets w p fn ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost) := by
  sep_enter x with hm hpB hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
  rcases x with ⟨A, m, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
  dsimp only [lcWrite10Cost] at *
  sep_step; rw [glue_set_after A w0 (o := A.length + 0) (by wr_omega) (by wr_omega)]
  sep_step; rw [glue_set_after (A ++ [w0]) w1 (o := A.length + 1) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1]) w2 (o := A.length + 2) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2]) w3 (o := A.length + 3) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2] ++ [w3]) w4 (o := A.length + 4) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2] ++ [w3] ++ [w4]) w5 (o := A.length + 5) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2] ++ [w3] ++ [w4] ++ [w5]) w6 (o := A.length + 6) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2] ++ [w3] ++ [w4] ++ [w5] ++ [w6]) w7 (o := A.length + 7) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2] ++ [w3] ++ [w4] ++ [w5] ++ [w6] ++ [w7]) w8 (o := A.length + 8) (by wr_omega) (by simp)]
  sep_step; rw [glue_set_after (A ++ [w0] ++ [w1] ++ [w2] ++ [w3] ++ [w4] ++ [w5] ++ [w6] ++ [w7] ++ [w8]) w9
    (o := A.length + 9) (by wr_omega) (by simp)]
  have hclean : ((((((((((A ++ [w0]) ++ [w1]) ++ [w2]) ++ [w3]) ++ [w4]) ++ [w5]) ++ [w6]) ++ [w7]) ++ [w8]) ++ [w9]) ++
      List.replicate (m - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1) 0 =
      (A ++ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]) ++ List.replicate (m - 10) 0 := by
    simp [List.append_assoc, Nat.sub_sub]
  rw [hclean]
  sep_run

/-! ## 2. `lcRefineTabs`: `faceAs`, `faceBs`, and chord table after refinement -/

@[expose] public section

/-- Build `lcRefineFaceAs`, `lcRefineFaceBs`, and `lcRefineChordTabDet` from the cell arrays of
`cells` and the label-code table `tab cap M'.labN` of `M'`. Return the final `base`. -/
wram_def lcRefineTabs (write10 : ℕ)
    (F0, center, nc, pFace, pNp, pPF, pPO, pLb, pFA, pFB, pCh) {
  base := F0
  for k in 0 .. nc {
    off := 10 * k
    if k == center {
      f0 := mem[pFace + k]
      mem[pFA + k] := f0
      mem[pFB + k] := f0
      r := write10(pCh, off, 0, 0, 0, 0, f0, f0, f0, f0, f0, f0)
    } else {
      np := mem[pNp + k]
      if np == 2 {
        c0 := mem[pLb + base]
        u := c0 - 1
        po := mem[pPO + k]
        p0 := mem[pPF + po]
        p1 := mem[pPF + (po + 1)]
        ch01 := base + 1
        if p0 == u {
          ch01 := base
        }
        ch10 := base + 1
        if p1 == u {
          ch10 := base
        }
        mem[pFA + k] := base
        mem[pFB + k] := base + 2
        r := write10(pCh, off, 2, p0, p1, 0, ch01, ch10, 0, 0, 0, 0)
        base := base + 4
      } else {
        if np == 3 {
          c0 := mem[pLb + (base + 2)]
          u := c0 - 1
          c1 := mem[pLb + (base + 6)]
          v := c1 - 1
          c2 := mem[pLb + (base + 10)]
          w0 := c2 - 1
          mem[pFA + k] := base + 2
          mem[pFB + k] := base + 2
          r := write10(pCh, off, 3, u, v, w0, base + 2, base + 3, base + 6, base + 7, base + 10, base + 11)
          base := base + 12
        } else {
          f0 := mem[pFace + k]
          mem[pFA + k] := f0
          mem[pFB + k] := f0
          r := write10(pCh, off, 0, 0, 0, 0, f0, f0, f0, f0, f0, f0)
        }
      }
    }
  }
  return base
}

/-- Input of `lcRefineTabs`. -/
structure RefineTabsInput where
  F0 : ℕ
  M' : NodeMap
  cap : ℕ
  cells : List Cell
  center : ℕ

/-- Specification of `lcRefineTabs`: writes `lcRefineFaceAs`, `lcRefineFaceBs`, and
`lcRefineChordTabDet`. -/
def lcRefineTabsSpec (w : ℕ) : Spec RefineTabsInput where
  pre := fun x args =>
    ⨆ (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pLb : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ),
      let nc := x.cells.length
      let ps := x.cells.map Cell.ports
      let bEnd := lcRefineCellBase x.F0 x.cells x.center nc
      ⌜args = [x.F0, x.center, nc, pFace, pNp, pPF, pPO, pLb, pFA, pFB, pCh] ∧
        bEnd ≤ x.cap ∧ x.M'.F ≤ x.cap ∧
        pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + ps.flatten.length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pLb + x.cap < 2 ^ w ∧ pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pCh + 10 * nc < 2 ^ w ∧ x.center < 2 ^ w ∧ 12 < 2 ^ w⌝ *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pLb (tab x.cap x.M'.labN) *
      Assn.free pFA nc * Assn.free pFB nc * Assn.free pCh (10 * nc)
  post := fun x args ret =>
    ⨆ (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pLb : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ),
      let nc := x.cells.length
      let ps := x.cells.map Cell.ports
      ⌜args = [x.F0, x.center, nc, pFace, pNp, pPF, pPO, pLb, pFA, pFB, pCh] ∧
        ret = lcRefineCellBase x.F0 x.cells x.center nc⌝ *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pLb (tab x.cap x.M'.labN) *
      Assn.list pFA (lcRefineFaceAs x.F0 x.M' x.cells x.center) *
      Assn.list pFB (lcRefineFaceBs x.F0 x.M' x.cells x.center) *
      Assn.list pCh (lcRefineChordTabDet x.F0 x.M' x.cells x.center)

/-- Cost of `lcRefineTabs`: `O(|cells| + 1)`. -/
def lcRefineTabsCost (nc : ℕ) : ℕ := 260 * nc + 40

end

private theorem lcRefineCellBase_mono (F0 : ℕ) (cells : List Cell) (center : ℕ)
    {k1 k2 : ℕ} (h : k1 ≤ k2) :
    lcRefineCellBase F0 cells center k1 ≤ lcRefineCellBase F0 cells center k2 := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by wr_omega
    subst this; exact le_rfl
  | succ k2 ih =>
    by_cases hk : k1 ≤ k2
    · refine le_trans (ih hk) ?_
      rw [lcRefineCellBase_succ]
      dsimp only
      split_ifs <;> wr_omega
    · have : k1 = k2 + 1 := by wr_omega
      subst this; exact le_rfl

private theorem chordTabPref_length (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center k : ℕ) :
    ((List.range k).flatMap fun i =>
      lcRefineChordRow M' (cells.getD i emptyCell) (decide (i = center))
        (lcRefineCellBase F0 cells center i)).length = 10 * k := by
  rw [List.length_flatMap]
  have hm : ((List.range k).map fun i =>
      (lcRefineChordRow M' (cells.getD i emptyCell) (decide (i = center))
        (lcRefineCellBase F0 cells center i)).length) = List.replicate k 10 := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp [lcRefineChordRow_length]
  rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

set_option maxHeartbeats 4000000 in
public theorem lcRefineTabs_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRefineTabs write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRefineTabsSpec w).withCost fun x _ => lcRefineTabsCost x.cells.length) := by
  sep_enter x with hbCap hMFcap hpFa hpNp hpPF hpPO hpLb hpFA hpFB hpCh hcen hw12
  rcases x with ⟨F0, M', cap, cells, center⟩
  dsimp only [lcRefineTabsCost] at *
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set FA := lcRefineFaceAs F0 M' cells center with hFA
  wr_set FB := lcRefineFaceBs F0 M' cells center with hFB
  have hFAL : FA.length = nc := by simp [FA, lcRefineFaceAs, nc]
  have hFBL : FB.length = nc := by simp [FB, lcRefineFaceBs, nc]
  have hPOL : (csrListOffs ps).length = nc + 1 := by simp [csrListOffs, ps, nc]
  have hbCap' : lcRefineCellBase F0 cells center nc ≤ cap := hbCap
  let gA : ℕ → ℕ := fun k => FA.getD k 0
  let gB : ℕ → ℕ := fun k => FB.getD k 0
  let chPref (k : ℕ) : List ℕ :=
    (List.range k).flatMap fun i =>
      lcRefineChordRow M' (cells.getD i emptyCell) (decide (i = center))
        (lcRefineCellBase F0 cells center i)
  sep_apply (show Assn.free pFA nc = Assn.list pFA (glueTabPref nc 0 gA) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pFB nc = Assn.list pFB (glueTabPref nc 0 gB) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pCh (10 * nc) =
      Assn.list pCh (chPref 0 ++ List.replicate (10 * nc - 10 * 0) 0) by
    simp [chPref, Assn.free])
  sep_step
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[F0, center, nc, pFace, pNp, pPF, pPO, pLb, pFA, pFB, pCh,
      lcRefineCellBase F0 cells center k, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.2.2.2.2.2],
     k ≤ nc, 240 * (nc - k) + 8,
     [Assn.list pFace (cells.map Cell.face),
      Assn.list pNp (cells.map fun c => c.ports.length),
      Assn.list pPF ps.flatten, Assn.list pPO (csrListOffs ps),
      Assn.list pLb (tab cap M'.labN),
      Assn.list pFA (glueTabPref nc k gA), Assn.list pFB (glueTabPref nc k gB),
      Assn.list pCh (chPref k ++ List.replicate (10 * nc - 10 * k) 0)]⟩)
    with ⟨off0, f00, r0, np0, c00, u0, lo0, p00, p10, ch010, ch100, c10, v0, c20, w00⟩
  · have hk : k < nc := by wr_omega
    have hkc : k < cells.length := hk
    wr_set b := lcRefineCellBase F0 cells center k with hb
    have hb_next := lcRefineCellBase_succ F0 cells center k
    have hb_le_end : lcRefineCellBase F0 cells center (k + 1) ≤
        lcRefineCellBase F0 cells center nc := lcRefineCellBase_mono F0 cells center (by wr_omega)
    have hchL : (chPref k).length = 10 * k := chordTabPref_length F0 M' cells center k
    have hch_succ : chPref (k + 1) = chPref k ++
        lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b := by
      simp [chPref, List.range_succ, b]
    have hgetC : cells.getD k emptyCell = cells[k] := List.getD_eq_getElem _ _ hkc
    have hPL_A := glueTabPref_length gA (le_of_lt hk)
    have hPL_B := glueTabPref_length gB (le_of_lt hk)
    have hFAk : gA k = if k = center then cells[k].face
        else (lcCellRefMeta M' cells[k] b).1 := by
      show FA.getD k 0 = _
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [FA, lcRefineFaceAs, List.getElem_map, List.getElem_range, hgetC, b]
    have hFBk : gB k = if k = center then cells[k].face
        else (lcCellRefMeta M' cells[k] b).2.1 := by
      show FB.getD k 0 = _
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [FB, lcRefineFaceBs, List.getElem_map, List.getElem_range, hgetC, b]
    have hrem10 : 10 * nc - 10 * k - 10 = 10 * nc - 10 * (k + 1) := by wr_omega
    sep_words
    sep_step
    sep_step
    · -- k = center
      have hb_stay : lcRefineCellBase F0 cells center (k + 1) = b := by
        rw [hb_next, ite_eq_left hcond]
      sep_step
      have hf0' : f0 = cells[k].face := by rw [hf0, List.getElem_map]
      subst hf0'
      have hsetA := glueTabPref_set_of gA hk (v := cells[k].face) (by rw [hFAk, ite_eq_left hcond])
      have hsetB := glueTabPref_set_of gB hk (v := cells[k].face) (by rw [hFBk, ite_eq_left hcond])
      sep_step
      sep_step
      have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
          [0, 0, 0, 0, cells[k].face, cells[k].face, cells[k].face, cells[k].face,
            cells[k].face, cells[k].face] := by
        unfold lcRefineChordRow; simp only [decide_eq_true hcond, ↓reduceIte, hgetC]
      sep_step from (⟨chPref k, 10 * nc - 10 * k, 0, 0, 0, 0, cells[k].face, cells[k].face,
        cells[k].face, cells[k].face, cells[k].face, cells[k].face⟩ : Write10Input)
      · rw [← hrow, ← hch_succ, hrem10]
      · dsimp only [lcWrite10Cost]; wr_omega
    · -- k ≠ center
      sep_step
      have hnp' : np = cells[k].ports.length := by rw [hnp, List.getElem_map]
      subst hnp'
      sep_step
      · -- np = 2
        have hb4 : lcRefineCellBase F0 cells center (k + 1) = b + 4 := by
          rw [hb_next, ite_eq_right hcond, hgetC, ite_eq_left hcond_1]
        have hblt : b < cap := by wr_omega
        sep_step
        have hc0' : c0 = M'.labN b := by rw [hc0, surf_getElem_tab]
        subst hc0'
        sep_step
        subst hu
        have hoffs : (csrListOffs ps)[k]'(by simp [csrListOffs, ps]; wr_omega) =
            (ps.take k).flatten.length := by simp only [csrListOffs, List.getElem_ofFn]
        have hsl := glue_flatten_slice ps (by simp [ps]; exact hkc) []
        have hpk : ps[k]'(by simp [ps]; exact hkc) = cells[k].ports := by simp [ps]
        have htake_le := glueFlat_take_length_le ps (k + 1)
        have htake_succ : (ps.take (k + 1)).flatten.length =
            (ps.take k).flatten.length + cells[k].ports.length := by
          rw [glueFlat_take_succ ps (by simp [ps]; exact hkc), List.length_append, hpk]
        sep_step
        have hpo' : po = (ps.take k).flatten.length := hpo.trans hoffs
        subst hpo'
        have hp_at : ∀ d (hd : d < 2),
            ps.flatten[(ps.take k).flatten.length + d]'(by wr_omega) = cells[k].ports.getD d 0 := by
          intro d hd
          have h1 : (ps.flatten.drop (ps.take k).flatten.length).take cells[k].ports.length =
              cells[k].ports := by
            have := hsl.1; rwa [List.append_nil, hpk] at this
          have h2 : ps.flatten[(ps.take k).flatten.length + d]'(by wr_omega) =
              ((ps.flatten.drop (ps.take k).flatten.length).take cells[k].ports.length)[d]'(by
                rw [h1]; wr_omega) := by
            simp only [List.getElem_take, List.getElem_drop]
          rw [h2, List.getD_eq_getElem _ _ (by wr_omega)]
          simp only [h1]
        sep_step
        have hp0' : p0 = cells[k].ports.getD 0 0 := by
          rw [hp0]; simpa using hp_at 0 (by wr_omega)
        subst hp0'
        sep_step
        have hp1' : p1 = cells[k].ports.getD 1 0 := by
          rw [hp1]; exact hp_at 1 (by wr_omega)
        subst hp1'
        sep_step
        sep_step
        · sep_step
          sep_step
          sep_step
          · sep_step
            have hsetA := glueTabPref_set_of gA hk (v := b) (by
              rw [hFAk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            have hsetB := glueTabPref_set_of gB hk (v := b + 2) (by
              rw [hFBk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            sep_step
            sep_step
            have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
                [2, cells[k].ports.getD 0 0, cells[k].ports.getD 1 0, 0, b, b, 0, 0, 0, 0] := by
              rw [hgetC]; unfold lcRefineChordRow; dsimp only
              rw [decide_eq_false hcond, ite_eq_right Bool.false_ne_true, ite_eq_left hcond_1,
                ite_eq_left hcond_2, ite_eq_left hcond_3]
            sep_step from (⟨chPref k, 10 * nc - 10 * k, 2, cells[k].ports.getD 0 0,
              cells[k].ports.getD 1 0, 0, b, b, 0, 0, 0, 0⟩ : Write10Input)
            rw [← hrow, ← hch_succ, hrem10, hb4]
            dsimp only [lcWrite10Cost]
            sep_step
          · sep_step
            have hsetA := glueTabPref_set_of gA hk (v := b) (by
              rw [hFAk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            have hsetB := glueTabPref_set_of gB hk (v := b + 2) (by
              rw [hFBk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            sep_step
            sep_step
            have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
                [2, cells[k].ports.getD 0 0, cells[k].ports.getD 1 0, 0, b, b + 1, 0, 0, 0, 0] := by
              rw [hgetC]; unfold lcRefineChordRow; dsimp only
              rw [decide_eq_false hcond, ite_eq_right Bool.false_ne_true, ite_eq_left hcond_1,
                ite_eq_left hcond_2, ite_eq_right hcond_3]
            sep_step from (⟨chPref k, 10 * nc - 10 * k, 2, cells[k].ports.getD 0 0,
              cells[k].ports.getD 1 0, 0, b, b + 1, 0, 0, 0, 0⟩ : Write10Input)
            rw [← hrow, ← hch_succ, hrem10, hb4]
            dsimp only [lcWrite10Cost]
            sep_step
        · sep_step
          sep_step
          sep_step
          · sep_step
            have hsetA := glueTabPref_set_of gA hk (v := b) (by
              rw [hFAk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            have hsetB := glueTabPref_set_of gB hk (v := b + 2) (by
              rw [hFBk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            sep_step
            sep_step
            have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
                [2, cells[k].ports.getD 0 0, cells[k].ports.getD 1 0, 0, b + 1, b, 0, 0, 0, 0] := by
              rw [hgetC]; unfold lcRefineChordRow; dsimp only
              rw [decide_eq_false hcond, ite_eq_right Bool.false_ne_true, ite_eq_left hcond_1,
                ite_eq_right hcond_2, ite_eq_left hcond_3]
            sep_step from (⟨chPref k, 10 * nc - 10 * k, 2, cells[k].ports.getD 0 0,
              cells[k].ports.getD 1 0, 0, b + 1, b, 0, 0, 0, 0⟩ : Write10Input)
            rw [← hrow, ← hch_succ, hrem10, hb4]
            dsimp only [lcWrite10Cost]
            sep_step
          · sep_step
            have hsetA := glueTabPref_set_of gA hk (v := b) (by
              rw [hFAk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            have hsetB := glueTabPref_set_of gB hk (v := b + 2) (by
              rw [hFBk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1])
            sep_step
            sep_step
            have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
                [2, cells[k].ports.getD 0 0, cells[k].ports.getD 1 0, 0, b + 1, b + 1, 0, 0, 0, 0] := by
              rw [hgetC]; unfold lcRefineChordRow; dsimp only
              rw [decide_eq_false hcond, ite_eq_right Bool.false_ne_true, ite_eq_left hcond_1,
                ite_eq_right hcond_2, ite_eq_right hcond_3]
            sep_step from (⟨chPref k, 10 * nc - 10 * k, 2, cells[k].ports.getD 0 0,
              cells[k].ports.getD 1 0, 0, b + 1, b + 1, 0, 0, 0, 0⟩ : Write10Input)
            rw [← hrow, ← hch_succ, hrem10, hb4]
            dsimp only [lcWrite10Cost]
            sep_step
      · -- np ≠ 2
        sep_step
        · -- np = 3
          have hb12 : lcRefineCellBase F0 cells center (k + 1) = b + 12 := by
            rw [hb_next, ite_eq_right hcond, hgetC, ite_eq_right hcond_1, ite_eq_left hcond_2]
          sep_step
          have hc0' : c0 = M'.labN (b + 2) := by rw [hc0, surf_getElem_tab]
          subst hc0'
          sep_step
          sep_step
          have hc1' : c1 = M'.labN (b + 6) := by rw [hc1, surf_getElem_tab]
          subst hc1'
          sep_step
          sep_step
          have hc2' : c2 = M'.labN (b + 10) := by rw [hc2, surf_getElem_tab]
          subst hc2'
          sep_step
          have hsetA := glueTabPref_set_of gA hk (v := b + 2) (by
            rw [hFAk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_2])
          have hsetB := glueTabPref_set_of gB hk (v := b + 2) (by
            rw [hFBk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_2])
          sep_step
          sep_step
          have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
              [3, M'.labN (b + 2) - 1, M'.labN (b + 6) - 1, M'.labN (b + 10) - 1,
                b + 2, b + 3, b + 6, b + 7, b + 10, b + 11] := by
            rw [hgetC]; simp [lcRefineChordRow, hcond, hcond_2]
          sep_step from (⟨chPref k, 10 * nc - 10 * k, 3, M'.labN (b + 2) - 1,
            M'.labN (b + 6) - 1, M'.labN (b + 10) - 1,
            b + 2, b + 3, b + 6, b + 7, b + 10, b + 11⟩ : Write10Input)
          rw [← hrow, ← hch_succ, hrem10, hb12]
          dsimp only [lcWrite10Cost]
          sep_step
        · -- np ∉ {2, 3}
          have hb_stay : lcRefineCellBase F0 cells center (k + 1) = b := by
            rw [hb_next, ite_eq_right hcond, hgetC, ite_eq_right hcond_1, ite_eq_right hcond_2]
          sep_step
          have hf0' : f0 = cells[k].face := by rw [hf0, List.getElem_map]
          subst hf0'
          have hsetA := glueTabPref_set_of gA hk (v := cells[k].face) (by
            rw [hFAk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1, hcond_2])
          have hsetB := glueTabPref_set_of gB hk (v := cells[k].face) (by
            rw [hFBk, ite_eq_right hcond]; simp [lcCellRefMeta, hcond_1, hcond_2])
          sep_step
          sep_step
          have hrow : lcRefineChordRow M' (cells.getD k emptyCell) (decide (k = center)) b =
              [0, 0, 0, 0, cells[k].face, cells[k].face, cells[k].face, cells[k].face,
                cells[k].face, cells[k].face] := by
            unfold lcRefineChordRow
            simp only [decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte, hgetC, hcond_1, hcond_2]
          sep_step from (⟨chPref k, 10 * nc - 10 * k, 0, 0, 0, 0, cells[k].face, cells[k].face,
            cells[k].face, cells[k].face, cells[k].face, cells[k].face⟩ : Write10Input)
          · rw [← hrow, ← hch_succ, hrem10]
          · dsimp only [lcWrite10Cost]; wr_omega
  · have hA_fin : glueTabPref nc nc gA = FA := by
      rw [glueTabPref_self, show nc = FA.length from hFAL.symm, glue_tab_getD]
    have hB_fin : glueTabPref nc nc gB = FB := by
      rw [glueTabPref_self, show nc = FB.length from hFBL.symm, glue_tab_getD]
    have hCh_fin : chPref nc ++ List.replicate (10 * nc - 10 * nc) 0 =
        lcRefineChordTabDet F0 M' cells center := by
      simp [chPref, lcRefineChordTabDet, nc]
    rw [hA_fin, hB_fin, hCh_fin]
    sep_run

end MinorDecomp
