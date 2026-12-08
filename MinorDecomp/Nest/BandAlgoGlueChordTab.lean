/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueCells
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: the chords and the shrunk faces of a cylinder

A cylinder is written as words by `encParts` of its parts (`cylParts`). Its last parts hold, for
each cell, the flags of the chords between the ordered pairs of its terminals
(`TracedMap.chordWords`), and its parts `6`, `7` and `8` hold the two shrunk faces of each cell and
the side chosen in it. The tracing modules (`"bandTraceCycle"`, `"bandTraceRail"`) read the chords
from a table with ten words per cell (`chordLookup10`), and the restriction reads the shrunk face of
each cell for the chosen side (`TracedMap.shrunkFace`). This file builds both from the words of the
cylinder.

1. `lcCylChordTab` writes `lcChordTabDet`: for each cell, its number of terminals, its first three
   terminals, and six words of its chord flags. For a cell with at most three terminals,
   `chordLookup10` on this table gives the chord of any two distinct terminals
   (`lcChordTabDet_lookup`), since the flags of a cell are a square table, one row per terminal
   (`glue_chordWords_getD`).
2. `lcSelectShrunk` writes `lcSelectShrunkDet` of parts `6`, `7` and `8`. For a cylinder this is
   the list of the shrunk faces for the chosen sides (`lcSelectShrunkDet_cylParts`), since the
   shrunk face of a cell depends only on the side chosen in that cell.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

theorem glueTabPref_len (cap k : ℕ) (f : ℕ → ℕ) :
    (glueTabPref cap k f).length = k + (cap - k) := by
  simp [glueTabPref]

attribute [sep_len] glueTabPref_len

theorem glueTabPref_set_to {cap k k' v : ℕ} (f : ℕ → ℕ) (hk : k < cap) (hk' : k' = k + 1)
    (hv : v = f k) : (glueTabPref cap k f).set k v = glueTabPref cap k' f := by
  subst hk' hv; exact glueTabPref_set f hk

/-! ## 1. The chord table -/

/-- Word `t < 10` of the row of the chord table of cell `c`, whose chord flags are `W`: the number
`np` of terminals, the first three terminals, then the flags at `1`, `m`, `m + 2`, `2m + 1`, `2m`
and `2`, for `m = min np 3`. For `np = 3` these are the chords from terminal `0` to `1`, `1` to `0`,
`1` to `2`, `2` to `1`, `2` to `0` and `0` to `2`, as `chordLookup10` reads them. -/
@[expose] def lcChordWord (c : Cell) (W : List ℕ) (t : ℕ) : ℕ :=
  let np := c.ports.length
  let m := np - (np - 3)
  match t with
  | 0 => np
  | 1 => c.ports.getD 0 0
  | 2 => c.ports.getD 1 0
  | 3 => c.ports.getD 2 0
  | 4 => W.getD 1 0
  | 5 => W.getD m 0
  | 6 => W.getD (m + 2) 0
  | 7 => W.getD (2 * m + 1) 0
  | 8 => W.getD (2 * m) 0
  | _ => W.getD 2 0

/-- The chord table of the cells `cells`, whose chord flags are `Ws k` for cell `k`: ten words per
cell (`lcChordWord`). -/
@[expose] def lcChordTabDet (cells : List Cell) (Ws : ℕ → List ℕ) : List ℕ :=
  tab (10 * cells.length) fun z =>
    lcChordWord (cells.getD (z / 10) emptyCell) (Ws (z / 10)) (z % 10)

theorem lcChordTabDet_getD (cells : List Cell) (Ws : ℕ → List ℕ) {k t : ℕ}
    (hk : k < cells.length) (ht : t < 10) :
    (lcChordTabDet cells Ws).getD (10 * k + t) 0 = lcChordWord cells[k] (Ws k) t := by
  unfold lcChordTabDet
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), surf_getElem_tab,
    show (10 * k + t) / 10 = k by wr_omega, show (10 * k + t) % 10 = t by wr_omega,
    List.getD_eq_getElem _ _ hk]

/-- The flags of a square table, one row for each entry of `l`. -/
theorem glue_flatMap_square_getD {α : Type*} (L l : List α) (f : α → α → ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j < l.length) :
    (L.flatMap fun a => l.map fun b => f a b).getD (i * l.length + j) 0 = f L[i] l[j] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_map]
      rfl
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.flatMap_cons]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_nlinarith),
        show (i + 1) * l.length + j - (l.map fun b => f a b).length = i * l.length + j by
          simp; rw [Nat.succ_mul]; wr_omega,
        ih hi]
      rfl

/-- The flag of the chord from terminal `i` to terminal `j` of a cell other than the centre sits at
`i * np + j` of its chord words. -/
theorem glue_chordWords_getD {S : Society} {R : Rendition} (T : TracedMap S R)
    (c : Fin R.cells.length) (hc : c.1 ≠ R.center) {i j : ℕ} (hi : i < R.cells[c].ports.length)
    (hj : j < R.cells[c].ports.length) :
    (T.chordWords c).getD (i * R.cells[c].ports.length + j) 0 =
      ((T.cellData c hc).chord R.cells[c].ports[i] R.cells[c].ports[j]).1 := by
  unfold TracedMap.chordWords
  rw [dite_eq_right hc]
  exact glue_flatMap_square_getD _ _ (fun a b => ((T.cellData c hc).chord a b).1) hi hj

private theorem idx3_cases {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j)
    (h02 : ¬(i = 0 ∧ j = 2)) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
  wr_omega

/-- **The chord table gives the chords.** Let `Ws k` be the chord flags of cell `k` of a traced
map `T`. For a cell other than the centre with at most three terminals, `chordLookup10` on the chord
table gives the flag of the chord between any two distinct terminals. -/
theorem lcChordTabDet_lookup {S : Society} {R : Rendition} (T : TracedMap S R)
    {Ws : ℕ → List ℕ} (hWs : ∀ c : Fin R.cells.length, Ws c.1 = T.chordWords c)
    (c : Fin R.cells.length) (hc : c.1 ≠ R.center) (h3 : R.cells[c].ports.length ≤ 3)
    {a b : ℕ} (ha : a ∈ R.cells[c].ports) (hb : b ∈ R.cells[c].ports) (hab : a ≠ b) :
    chordLookup10 (lcChordTabDet R.cells Ws) c.1 a b = ((T.cellData c hc).chord a b).1 := by
  wr_set ps := R.cells[c].ports with hps
  have hck : c.1 < R.cells.length := c.2
  have hw : ∀ t, t < 10 → (lcChordTabDet R.cells Ws).getD (10 * c.1 + t) 0 =
      lcChordWord R.cells[c] (T.chordWords c) t := fun t ht => by
    rw [lcChordTabDet_getD _ _ hck ht, hWs c]; rfl
  have hW : ∀ i j (hi : i < ps.length) (hj : j < ps.length),
      (T.chordWords c).getD (i * ps.length + j) 0 = ((T.cellData c hc).chord ps[i] ps[j]).1 :=
    fun i j hi hj => glue_chordWords_getD T c hc hi hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i ≠ j := fun h => hab (by subst h; rfl)
  have hp : ∀ t (ht : t < ps.length), ps.getD t 0 = ps[t] := fun t ht => List.getD_eq_getElem _ _ ht
  unfold chordLookup10
  simp only [hw 1 (by wr_omega), hw 2 (by wr_omega), hw 3 (by wr_omega), hw 4 (by wr_omega), hw 5 (by wr_omega),
    hw 6 (by wr_omega), hw 7 (by wr_omega), hw 8 (by wr_omega), hw 9 (by wr_omega)]
  simp only [lcChordWord, ← hps]
  have hm : ps.length - (ps.length - 3) = ps.length := by wr_omega
  rw [hm]
  -- Each test that holds names two terminals with the values of `a` and `b`.
  have key : ∀ i' j' (hi' : i' < ps.length) (hj' : j' < ps.length) (n : ℕ),
      i' * ps.length + j' = n → ps[i] = ps[i'] → ps[j] = ps[j'] →
        (T.chordWords c).getD n 0 = ((T.cellData c hc).chord ps[i] ps[j]).1 := by
    intro i' j' hi' hj' n hn e1 e2
    rw [← hn, hW i' j' hi' hj', e1, e2]
  have e01 := key 0 1 (by wr_omega) (by wr_omega) 1 (by wr_omega)
  have e10 := key 1 0 (by wr_omega) (by wr_omega) ps.length (by wr_omega)
  rcases (show ps.length = 2 ∨ ps.length = 3 by wr_omega) with h2 | h2
  · rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by wr_omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hp 0 (by wr_omega), hp 1 (by wr_omega), ite_eq_left ⟨rfl, rfl⟩]; exact e01 rfl rfl
    · rw [hp 0 (by wr_omega), hp 1 (by wr_omega)]
      by_cases t1 : ps[1] = ps[0] ∧ ps[0] = ps[1]
      · rw [ite_eq_left t1]; exact e01 t1.1 t1.2
      · rw [ite_eq_right t1, ite_eq_left ⟨rfl, rfl⟩]; exact e10 rfl rfl
  · have e12 := key 1 2 (by wr_omega) (by wr_omega) (ps.length + 2) (by wr_omega)
    have e21 := key 2 1 (by wr_omega) (by wr_omega) (2 * ps.length + 1) (by wr_omega)
    have e20 := key 2 0 (by wr_omega) (by wr_omega) (2 * ps.length) (by wr_omega)
    have e02 := key 0 2 (by wr_omega) (by wr_omega) 2 (by wr_omega)
    rw [hp 0 (by wr_omega), hp 1 (by wr_omega), hp 2 (by wr_omega)]
    split_ifs with t1 t2 t3 t4 t5
    · exact e01 t1.1 t1.2
    · exact e10 t2.1 t2.2
    · exact e12 t3.1 t3.2
    · exact e21 t4.1 t4.2
    · exact e20 t5.1 t5.2
    · have : i = 0 ∧ j = 2 := by
        by_contra hne
        rcases idx3_cases (h2 ▸ hi) (h2 ▸ hj) hij hne with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact t1 ⟨rfl, rfl⟩
        · exact t2 ⟨rfl, rfl⟩
        · exact t3 ⟨rfl, rfl⟩
        · exact t4 ⟨rfl, rfl⟩
        · exact t5 ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := this
      exact e02 rfl rfl

end


/-! ## 2. The procedures of the chord table -/

theorem cellPortCode_sub_one (c : Cell) (j : ℕ) : cellPortCode c j - 1 = c.ports.getD j 0 := by
  rw [cellPortCode_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by wr_omega)]

@[expose] public section

/-- Word `j` of the `len` words that start at `st` in the list at `p`, or `0` when `len ≤ j`. -/
wram_def lcReadOr0 (p, st, len, j) {
  x := 0
  if j < len {
    x := mem[p + st + j]
  }
  return x
}

/-- The input is the list `enc` at `p`, the position `st` of the words `W` in it, and `j`. -/
def lcReadOr0Spec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (enc, st, W, j) args =>
    ⨆ (p : ℕ),
      ⌜args = [p, st, W.length, j] ∧ (enc.drop st).take W.length = W ∧
        st + W.length ≤ enc.length ∧ p + enc.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list p enc
  post := fun (enc, st, W, j) args ret =>
    ⨆ (p : ℕ),
      ⌜args = [p, st, W.length, j] ∧ ret = W.getD j 0⌝ * Assn.list p enc

/-- Write the chord table of the `nc` cells to `pOut`. The chord flags of cell `k` are part
`base + k` of the parts written by `encParts` at `pCyl`. The numbers of terminals and the codes of
the first three terminals of the cells are at `pNp`, `pC0`, `pC1` and `pC2`. -/
wram_def lcCylChordTab (readOr0 : ℕ) (pCyl, base, nc, pNp, pC0, pC1, pC2, pOut) {
  for k in 0 .. nc {
    st := mem[pCyl + base + k + 1]
    en := mem[pCyl + base + k + 2]
    len := en - st
    np := mem[pNp + k]
    m := np - (np - 3)
    o := 10 * k
    mem[pOut + o] := np
    c := mem[pC0 + k]
    mem[pOut + o + 1] := c - 1
    c := mem[pC1 + k]
    mem[pOut + o + 2] := c - 1
    c := mem[pC2 + k]
    mem[pOut + o + 3] := c - 1
    x := readOr0(pCyl, st, len, 1)
    mem[pOut + o + 4] := x
    x := readOr0(pCyl, st, len, m)
    mem[pOut + o + 5] := x
    x := readOr0(pCyl, st, len, m + 2)
    mem[pOut + o + 6] := x
    x := readOr0(pCyl, st, len, 2 * m + 1)
    mem[pOut + o + 7] := x
    x := readOr0(pCyl, st, len, 2 * m)
    mem[pOut + o + 8] := x
    x := readOr0(pCyl, st, len, 2)
    mem[pOut + o + 9] := x
  }
  return 0
}

/-- Input of `lcCylChordTab`: the parts `ls` written at `pCyl`, the part `base` of the chord flags
of the first cell, and the cells. -/
structure CylChordTabInput where
  ls : List (List ℕ)
  base : ℕ
  cells : List Cell

/-- The post owns the chord table `lcChordTabDet` of the cells, whose chord flags are the parts
`base + k`. -/
def lcCylChordTabSpec (w : ℕ) : Spec CylChordTabInput where
  pre := fun x args =>
    let nc := x.cells.length
    ⨆ (pCyl : ℕ) (pNp : ℕ) (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ) (pOut : ℕ),
      ⌜args = [pCyl, x.base, nc, pNp, pC0, pC1, pC2, pOut] ∧ x.base + nc ≤ x.ls.length ∧
        pCyl + (encParts x.ls).length < 2 ^ w ∧ x.base + (encParts x.ls).length < 2 ^ w ∧
        pNp + nc < 2 ^ w ∧ pC0 + nc < 2 ^ w ∧ pC1 + nc < 2 ^ w ∧ pC2 + nc < 2 ^ w ∧
        pOut + 10 * nc < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts x.ls) * Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pC0 (x.cells.map fun c => cellPortCode c 0) *
      Assn.list pC1 (x.cells.map fun c => cellPortCode c 1) *
      Assn.list pC2 (x.cells.map fun c => cellPortCode c 2) * Assn.free pOut (10 * nc)
  post := fun x args ret =>
    let nc := x.cells.length
    ⨆ (pCyl : ℕ) (pNp : ℕ) (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ) (pOut : ℕ),
      ⌜args = [pCyl, x.base, nc, pNp, pC0, pC1, pC2, pOut] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts x.ls) * Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pC0 (x.cells.map fun c => cellPortCode c 0) *
      Assn.list pC1 (x.cells.map fun c => cellPortCode c 1) *
      Assn.list pC2 (x.cells.map fun c => cellPortCode c 2) *
      Assn.list pOut (lcChordTabDet x.cells fun k => x.ls.getD (x.base + k) [])

/-- Cost of `lcCylChordTab`: `O(|cells| + 1)`. -/
def lcCylChordTabCost (nc : ℕ) : ℕ := 400 * nc + 20

end

public theorem lcReadOr0_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcReadOr0) :
    Meets w p fn ((lcReadOr0Spec w).withCost fun _ _ => 25) := by
  sep_enter ⟨enc, st, W, j⟩ with hsl hle hpE hw1
  sep_step
  sep_step
  · sep_step
    sep_step
    have hx : x = W.getD j 0 := by
      rw [hx, ← List.getD_eq_getElem _ 0, ← hsl]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hcond, ↓reduceIte,
        List.getElem?_drop]
    subst hx
    rfl
  · sep_run

set_option maxHeartbeats 4000000 in
public theorem lcCylChordTab_meets {w : ℕ} {p : Program} {fn readOr0 : ℕ}
    (hp : p.procs[fn]? = some (lcCylChordTab readOr0))
    (hrd : Meets w p readOr0 ((lcReadOr0Spec w).withCost fun _ _ => 25)) :
    Meets w p fn ((lcCylChordTabSpec w).withCost fun x _ =>
      lcCylChordTabCost x.cells.length) := by
  sep_enter x with hbase hpC hbC hpNp hpC0 hpC1 hpC2 hpO hw
  rcases x with ⟨ls, base, cells⟩
  dsimp only at *
  dsimp only [lcCylChordTabCost]
  wr_set nc := cells.length with hnc
  let f : ℕ → ℕ := fun z =>
    lcChordWord (cells.getD (z / 10) emptyCell) (ls.getD (base + z / 10) []) (z % 10)
  sep_apply (show Assn.free pOut (10 * nc) = Assn.list pOut (glueTabPref (10 * nc) 0 f) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, base, nc, pNp, pC0, pC1, pC2, pOut, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2],
     k ≤ nc, 390 * (nc - k) + 2,
     [Assn.list pCyl (encParts ls), Assn.list pNp (cells.map fun c => c.ports.length),
      Assn.list pC0 (cells.map fun c => cellPortCode c 0),
      Assn.list pC1 (cells.map fun c => cellPortCode c 1),
      Assn.list pC2 (cells.map fun c => cellPortCode c 2),
      Assn.list pOut (glueTabPref (10 * nc) (10 * k) f)]⟩)
    with ⟨st0, en0, len0, np0, m0, o0, c0, x0⟩
  · have hk : k < nc := by wr_omega
    have hbk : base + k < ls.length := by wr_omega
    have hS0 := encParts_getD_start ls (i := base + k) (by wr_omega)
    have hE0 := encParts_getD_start ls (i := base + k + 1) (by wr_omega)
    have hsucc := partStart_succ ls hbk
    have hdt := encParts_drop_take ls hbk
    have hle := partStart_add_le ls hbk
    have hencL := encParts_length ls
    sep_step
    have hst' : st = partStart ls (base + k) := by
      rw [hst, ← List.getD_eq_getElem _ 0, hS0]
    subst hst'
    sep_step
    have hen' : en = partStart ls (base + k + 1) := by
      rw [hen, ← List.getD_eq_getElem _ 0]; exact hE0
    subst hen'
    sep_step
    have hlen' : len = (ls.getD (base + k) []).length := by rw [hlen, hsucc]; wr_omega
    subst hlen'
    sep_step
    rw [List.getElem_map] at hnp
    subst hnp
    have hf : ∀ t, t < 10 → f (10 * k + t) = lcChordWord cells[k] (ls.getD (base + k) []) t :=
      fun t ht => by
        show lcChordWord (cells.getD ((10 * k + t) / 10) emptyCell)
          (ls.getD (base + (10 * k + t) / 10) []) ((10 * k + t) % 10) = _
        rw [show (10 * k + t) / 10 = k by wr_omega, show (10 * k + t) % 10 = t by wr_omega,
          List.getD_eq_getElem _ _ hk]
    sep_step
    have hs0 : (glueTabPref (10 * nc) (10 * k) f).set (10 * k) (cells[k].ports.length) =
        glueTabPref (10 * nc) (10 * k + 1) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (hf 0 (by wr_omega)).symm
    have hs1 : (glueTabPref (10 * nc) (10 * k + 1) f).set (10 * k + 1) (cells[k].ports.getD 0 0) =
        glueTabPref (10 * nc) (10 * k + 2) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (hf 1 (by wr_omega)).symm
    have hs2 : (glueTabPref (10 * nc) (10 * k + 2) f).set (10 * k + 2) (cells[k].ports.getD 1 0) =
        glueTabPref (10 * nc) (10 * k + 3) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (hf 2 (by wr_omega)).symm
    have hs3 : (glueTabPref (10 * nc) (10 * k + 3) f).set (10 * k + 3) (cells[k].ports.getD 2 0) =
        glueTabPref (10 * nc) (10 * k + 4) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (hf 3 (by wr_omega)).symm
    have hs4 : (glueTabPref (10 * nc) (10 * k + 4) f).set (10 * k + 4) ((ls.getD (base + k) []).getD 1 0) =
        glueTabPref (10 * nc) (10 * k + 5) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (hf 4 (by wr_omega)).symm
    have hs5 : (glueTabPref (10 * nc) (10 * k + 5) f).set (10 * k + 5) ((ls.getD (base + k) []).getD m 0) =
        glueTabPref (10 * nc) (10 * k + 6) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (by rw [hm]; exact (hf 5 (by wr_omega)).symm)
    have hs6 : (glueTabPref (10 * nc) (10 * k + 6) f).set (10 * k + 6) ((ls.getD (base + k) []).getD (m + 2) 0) =
        glueTabPref (10 * nc) (10 * k + 7) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (by rw [hm]; exact (hf 6 (by wr_omega)).symm)
    have hs7 : (glueTabPref (10 * nc) (10 * k + 7) f).set (10 * k + 7) ((ls.getD (base + k) []).getD (2 * m + 1) 0) =
        glueTabPref (10 * nc) (10 * k + 8) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (by rw [hm]; exact (hf 7 (by wr_omega)).symm)
    have hs8 : (glueTabPref (10 * nc) (10 * k + 8) f).set (10 * k + 8) ((ls.getD (base + k) []).getD (2 * m) 0) =
        glueTabPref (10 * nc) (10 * k + 9) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (by rw [hm]; exact (hf 8 (by wr_omega)).symm)
    have hs9 : (glueTabPref (10 * nc) (10 * k + 9) f).set (10 * k + 9) ((ls.getD (base + k) []).getD 2 0) =
        glueTabPref (10 * nc) (10 * (k + 1)) f :=
      glueTabPref_set_to f (by wr_omega) (by wr_omega) (hf 9 (by wr_omega)).symm
    sep_step
    sep_step
    rw [hs0]
    sep_step
    rw [List.getElem_map] at hc
    subst hc
    sep_step
    rw [cellPortCode_sub_one, hs1]
    sep_step
    rw [List.getElem_map] at hc
    subst hc
    sep_step
    rw [cellPortCode_sub_one, hs2]
    sep_step
    rw [List.getElem_map] at hc
    subst hc
    sep_step
    rw [cellPortCode_sub_one, hs3]
    sep_step from (encParts ls, partStart ls (base + k), ls.getD (base + k) [], 1)
    subst hx
    sep_step
    rw [hs4]
    sep_step from (encParts ls, partStart ls (base + k), ls.getD (base + k) [], m)
    subst hx
    sep_step
    rw [hs5]
    sep_step from (encParts ls, partStart ls (base + k), ls.getD (base + k) [], m + 2)
    subst hx
    sep_step
    rw [hs6]
    sep_step from (encParts ls, partStart ls (base + k), ls.getD (base + k) [], 2 * m + 1)
    subst hx
    sep_step
    rw [hs7]
    sep_step from (encParts ls, partStart ls (base + k), ls.getD (base + k) [], 2 * m)
    subst hx
    sep_step
    rw [hs8]
    sep_step from (encParts ls, partStart ls (base + k), ls.getD (base + k) [], 2)
    subst hx
    sep_step
  · rw [show 10 * nc = 10 * cells.length from rfl, glueTabPref_self]
    sep_run


/-- **The chord table of a cylinder gives its chords.** The chord flags of cell `k` of a cylinder
are its part `9 + 3s + 2K + k` (`cylParts_getD_chords`). -/
public theorem lcChordTabDet_cylParts_lookup {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : Fin R.cells.length)
    (hc : c.1 ≠ R.center) (h3 : R.cells[c].ports.length ≤ 3) {a b : ℕ}
    (ha : a ∈ R.cells[c].ports) (hb : b ∈ R.cells[c].ports) (hab : a ≠ b) :
    chordLookup10 (lcChordTabDet R.cells fun k =>
        (cylParts T hR arcChoice hN P).getD (9 + 3 * s + 2 * K + k) []) c.1 a b =
      ((T.cellData c hc).chord a b).1 :=
  lcChordTabDet_lookup T (fun c => cylParts_getD_chords T hR arcChoice hN P c) c hc h3 ha hb hab

/-! ## 3. The shrunk faces for the chosen sides -/

public section

/-- Entry `i < n`: entry `i` of `B` when entry `i` of `C` is `1`, and entry `i` of `A` if not. -/
@[expose] def lcSelectShrunkDet (A B C : List ℕ) (n : ℕ) : List ℕ :=
  tab n fun i => if C.getD i 0 = 1 then B.getD i 0 else A.getD i 0

/-- **The shrunk faces of a cylinder for its chosen sides.** The parts `6`, `7` and `8` of a
cylinder are the shrunk faces for the first side, for the second side, and the side chosen in each
cell. The shrunk face of a cell depends only on the side chosen in that cell. -/
theorem lcSelectShrunkDet_cylParts {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) :
    lcSelectShrunkDet ((cylParts T hR arcChoice hN P).getD 6 [])
        ((cylParts T hR arcChoice hN P).getD 7 []) ((cylParts T hR arcChoice hN P).getD 8 [])
        R.cells.length =
      List.ofFn fun i => (T.shrunkFace arcChoice i).1 := by
  rw [cylParts_getD_faceA, cylParts_getD_faceB, cylParts_getD_arcs]
  apply List.ext_getElem (by simp [lcSelectShrunkDet])
  intro i h1 h2
  have hi : i < R.cells.length := by simpa using h2
  simp only [lcSelectShrunkDet, surf_getElem_tab, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_ofFn]
  unfold TracedMap.shrunkFace
  cases arcChoice ⟨i, hi⟩ <;> simp

/-- Write the shrunk face of each of the `n` cells for its chosen side to `pOut`: the parts `6`,
`7` and `8` of the parts written by `encParts` at `pCyl`. -/
wram_def lcSelectShrunk (pCyl, n, pOut) {
  sA := mem[pCyl + 7]
  sB := mem[pCyl + 8]
  sC := mem[pCyl + 9]
  for i in 0 .. n {
    c := mem[pCyl + sC + i]
    if c == 1 {
      v := mem[pCyl + sB + i]
      mem[pOut + i] := v
    } else {
      v := mem[pCyl + sA + i]
      mem[pOut + i] := v
    }
  }
  return 0
}

/-- The input is the parts `ls` and the number `n` of cells. The post owns
`lcSelectShrunkDet` of the parts `6`, `7` and `8`. -/
def lcSelectShrunkSpec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun (ls, n) args =>
    ⨆ (pCyl : ℕ) (pOut : ℕ),
      ⌜args = [pCyl, n, pOut] ∧ 9 ≤ ls.length ∧ (ls.getD 6 []).length = n ∧
        (ls.getD 7 []).length = n ∧ (ls.getD 8 []).length = n ∧
        pCyl + (encParts ls).length < 2 ^ w ∧ pOut + n < 2 ^ w ∧ 9 < 2 ^ w⌝ *
      Assn.list pCyl (encParts ls) * Assn.free pOut n
  post := fun (ls, n) args ret =>
    ⨆ (pCyl : ℕ) (pOut : ℕ),
      ⌜args = [pCyl, n, pOut] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts ls) *
      Assn.list pOut (lcSelectShrunkDet (ls.getD 6 []) (ls.getD 7 []) (ls.getD 8 []) n)

/-- Cost of `lcSelectShrunk`: `O(n + 1)`. -/
def lcSelectShrunkCost (n : ℕ) : ℕ := 40 * n + 30

end

public theorem lcSelectShrunk_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcSelectShrunk) :
    Meets w p fn ((lcSelectShrunkSpec w).withCost fun x _ => lcSelectShrunkCost x.2) := by
  sep_enter ⟨ls, n⟩ with h9 hA hB hC hpC hpO hw
  dsimp only [lcSelectShrunkCost]
  let g : ℕ → ℕ := fun i =>
    if (ls.getD 8 []).getD i 0 = 1 then (ls.getD 7 []).getD i 0 else (ls.getD 6 []).getD i 0
  have hencL := encParts_length ls
  have h6 := encParts_getD_start ls (i := 6) (by wr_omega)
  have h7 := encParts_getD_start ls (i := 7) (by wr_omega)
  have h8 := encParts_getD_start ls (i := 8) (by wr_omega)
  have hl6 := partStart_add_le ls (i := 6) (by wr_omega)
  have hl7 := partStart_add_le ls (i := 7) (by wr_omega)
  have hl8 := partStart_add_le ls (i := 8) (by wr_omega)
  sep_apply (show Assn.free pOut n = Assn.list pOut (glueTabPref n 0 g) by
    rw [glueTabPref_zero]; rfl)
  sep_step
  have hsA' : sA = partStart ls 6 := by rw [hsA, ← List.getD_eq_getElem _ 0]; exact h6
  subst hsA'
  sep_step
  have hsB' : sB = partStart ls 7 := by rw [hsB, ← List.getD_eq_getElem _ 0]; exact h7
  subst hsB'
  sep_step
  have hsC' : sC = partStart ls 8 := by rw [hsC, ← List.getD_eq_getElem _ 0]; exact h8
  subst hsC'
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pCyl, n, pOut, partStart ls 6, partStart ls 7, partStart ls 8, i, st.1, st.2],
     i ≤ n, 30 * (n - i) + 2,
     [Assn.list pCyl (encParts ls), Assn.list pOut (glueTabPref n i g)]⟩)
    with ⟨c0, v0⟩
  · have hi : i < n := by wr_omega
    have rd : ∀ (t : ℕ) (ht : 6 ≤ t ∧ t ≤ 8) (h : partStart ls t + i < (encParts ls).length),
        (encParts ls)[partStart ls t + i] = (ls.getD t []).getD i 0 := fun t ht h => by
      rw [← List.getD_eq_getElem _ 0 h, encParts_getD_part ls (by wr_omega)
        (by rcases (show t = 6 ∨ t = 7 ∨ t = 8 by wr_omega) with rfl | rfl | rfl <;> wr_omega)]
    sep_step
    rw [rd 8 (by wr_omega)] at hc
    subst hc
    have hl := glueTabPref_length g hi.le
    sep_step
    · sep_step
      rw [rd 7 (by wr_omega)] at hv
      subst hv
      have hset := glueTabPref_set_of g hi (v := (ls.getD 7 []).getD i 0)
        (by show _ = ite _ _ _; rw [ite_eq_left hcond])
      sep_step
    · sep_step
      rw [rd 6 (by wr_omega)] at hv
      subst hv
      have hset := glueTabPref_set_of g hi (v := (ls.getD 6 []).getD i 0)
        (by show _ = ite _ _ _; rw [ite_eq_right hcond])
      sep_step
  · rw [glueTabPref_self]
    sep_run

end MinorDecomp
