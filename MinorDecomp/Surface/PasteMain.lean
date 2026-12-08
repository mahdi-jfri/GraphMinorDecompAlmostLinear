module

public import MinorDecomp.Surface.PasteEmit
public import MinorDecomp.Surface.PasteContract
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The parts of the paste program

The paste of Lemma 10.1 (M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026)) glues the host map and the map of the
rendition to paste along their boundary cycle faces. The program `pcPaste`
(`Surface/PasteProg.lean`) does it on words. This file gives the parts it needs.

* `pcLocate`: the position of a cell among the cells written as words.
* `PcSide`, `surfMapOut`, `pcEmitMap`: one map ready for the paste, as functions, and the program
  that writes the words of the pasted map from two of them.
* `surfSide`, `surfMapOut_eq`, `surf_paste_words`: the words that the program writes are the
  words of the paste (`cellPasteWords`).
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## The position of a cell -/

/-- Skip `i0` cells from position `p` on, and return the position after them. -/
wram_def pcLocate (src, p, i0) {
  for j in 0 .. i0 {
    a := mem[src + p]
    b := mem[src + p + a + 1]
    c := mem[src + p + a + b + 2]
    p := p + a + b + c + 4
  }
  return p
}

/-- `pcLocate` returns the position of the cell `i₀` among the cells written from position `p0`
of `W` on. -/
def pcLocateSpec (w : ℕ) : Spec (List ℕ × ℕ × List Cell × ℕ) where
  pre := fun (W, p0, cells, i₀) args => ⨆ (src : ℕ) (rest : List ℕ),
    ⌜args = [src, p0, i₀] ∧ W.drop p0 = cells.flatMap Cell.encode ++ rest ∧
      i₀ ≤ cells.length ∧ src + W.length < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list src W
  post := fun (W, p0, cells, i₀) args v => ⨆ (src : ℕ),
    ⌜args = [src, p0, i₀] ∧ v = p0 + ((cells.take i₀).flatMap Cell.encode).length⌝ *
    Assn.list src W

theorem pcLocate_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcLocate) :
    Meets w p f ((pcLocateSpec w).withCost fun x _ => 60 * x.2.2.2 + 10) := by
  sep_enter ⟨W, p0, cells, i₀⟩ with hW hi hWw hw1
  wr_set E := fun j => ((cells.take j).flatMap Cell.encode).length with hE
  sep_for (fun j (st : ℕ × ℕ × ℕ) => ⟨[src, p0 + E j, i₀, j, st.1, st.2.1, st.2.2],
    j ≤ i₀, 50 * (i₀ - j) + 2, [Assn.list src W]⟩) with ⟨a0, b0, c0⟩
  · have hhi' : j < cells.length := by wr_omega
    have hEj : W.drop (p0 + E j) = (cells.drop j).flatMap Cell.encode ++ rest :=
      surf_drop_cells hW j
    rw [List.drop_eq_getElem_cons hhi', List.flatMap_cons, List.append_assoc] at hEj
    obtain ⟨g1, g2, g3, -, -, -, -, -, -, g10⟩ := surf_cell_read hEj
    have hE1 : E (j + 1) = E j + cells[j].encode.length := by
      simp only [hE, List.take_add_one, List.getElem?_eq_getElem hhi', Option.toList_some,
        List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have henc : cells[j].encode.length = cells[j].ports.length + cells[j].verts.length +
        cells[j].edges.length + 4 := by
      simp [Cell.encode, encList]
      wr_omega
    have ga := surf_getElem_eq_of_getD g1 (by wr_omega)
    have gb := surf_getElem_eq_of_getD g2 (by wr_omega)
    have gc := surf_getElem_eq_of_getD g3 (by wr_omega)
    sep_step
    obtain rfl : a = cells[j].ports.length := ha.trans ga
    sep_step
    obtain rfl : b = cells[j].verts.length := hb.trans gb
    sep_step
    obtain rfl : c = cells[j].edges.length := hc.trans gc
    sep_run
  · sep_run

/-! ## The words of the pasted map -/

theorem surfCount_le (g : ℕ → Bool) (n : ℕ) : surfCount g n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [surfCount_succ]
    split_ifs <;> wr_omega

/-- One map ready for the paste, as functions: its tables `τ₀`, `τ₁`, `τ₂` and labels, the marks
and the walk of its boundary cycle face, the ranks, and the size `K` of its tables. -/
structure PcSide where
  /-- `τ₀`. -/
  t0 : ℕ → ℕ
  /-- `τ₁`. -/
  t1 : ℕ → ℕ
  /-- `τ₂`. -/
  t2 : ℕ → ℕ
  /-- The labels. -/
  lb : ℕ → ℕ
  /-- The marks of the boundary cycle face. -/
  mr : ℕ → ℕ
  /-- The walk around the boundary cycle face. -/
  wl : ℕ → ℕ
  /-- The ranks. -/
  rk : ℕ → ℕ
  /-- The size of the tables. -/
  K : ℕ

/-- The flag across the edge of `z` in the pasted map, for a flag `z` of the side `s`, with `o`
the other side, and `off`, `offo` the offsets of their flags (`NodeMap.pasteT2L`). -/
def surfT2Val (s o : PcSide) (off offo z : ℕ) : ℕ :=
  if s.mr (s.t2 z) = 0 then off + s.rk (s.t2 z)
  else offo + o.rk (o.t2 (o.wl (s.mr (s.t2 z) - 1)))

/-- The words that `pcEmitMap` writes, in the form of `NodeMap.pasteWords`. -/
def surfMapOut (s1 s2 : PcSide) (n1 n2 : ℕ) : List ℕ :=
  (n1 + n2) ::
    (surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
      surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K) ++
    (surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t1 z)) s1.K ++
      surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t1 z)) s2.K) ++
    (surfEmit (fun z => s1.mr z == 0) (surfT2Val s1 s2 0 n1) s1.K ++
      surfEmit (fun z => s2.mr z == 0) (surfT2Val s2 s1 n1 0) s2.K) ++
    (surfEmit (fun z => s1.mr z == 0) s1.lb s1.K ++ surfEmit (fun z => s2.mr z == 0) s2.lb s2.K)

theorem surfMapOut_length (s1 s2 : PcSide) (n1 n2 : ℕ) :
    (surfMapOut s1 s2 n1 n2).length = 1 + 4 * surfCount (fun z => s1.mr z == 0) s1.K +
      4 * surfCount (fun z => s2.mr z == 0) s2.K := by
  simp only [surfMapOut, List.length_cons, List.length_append, surfEmit_length]
  wr_omega

/-- Write the words of the pasted map: the number of flags, then `τ₀`, `τ₁`, `τ₂` and the labels,
each first at the flags of the host off its boundary cycle face, then at those of the child. -/
wram_def pcEmitMap (emitA emitT2 emitL : ℕ)
    (a1, mk1, wl1, rk1, K1, a2, mk2, wl2, rk2, K2, n1, n2, out, k) {
  mem[out + k] := n1 + n2
  k := k + 1
  k := emitA(a1, mk1, rk1, 0, K1, out, k)
  k := emitA(a2, mk2, rk2, n1, K2, out, k)
  k := emitA(a1 + K1, mk1, rk1, 0, K1, out, k)
  k := emitA(a2 + K2, mk2, rk2, n1, K2, out, k)
  k := emitT2(a1 + K1 + K1, mk1, rk1, 0, a2 + K2 + K2, wl2, rk2, n1, K1, out, k)
  k := emitT2(a2 + K2 + K2, mk2, rk2, n1, a1 + K1 + K1, wl1, rk1, 0, K2, out, k)
  k := emitL(a1 + K1 + K1 + K1, mk1, K1, out, k)
  k := emitL(a2 + K2 + K2 + K2, mk2, K2, out, k)
  return k
}

/-- The bounds on the values of the tables of a side that the passes need. -/
def PcSide.Bounded (s : PcSide) (Ko : ℕ) : Prop :=
  (∀ z, s.t0 z ≤ s.K) ∧ (∀ z, s.t1 z ≤ s.K) ∧ (∀ z, s.t2 z < s.K) ∧ (∀ z, s.wl z < s.K) ∧
    (∀ z, s.rk z ≤ s.K) ∧ ∀ z, s.mr z ≤ Ko

theorem surfT2_val (s o : PcSide) (K Ko n off offo : ℕ) (acc : List ℕ) (r : ℕ) :
    PcT2Idx.val ⟨s.t2, s.mr, s.rk, o.t2, o.wl, o.rk, K, Ko, n, off, offo, acc, r⟩ =
      surfT2Val s o off offo := rfl

/-- `pcEmitMap` appends `surfMapOut`. -/
def pcEmitMapSpec (w : ℕ) : Spec (PcSide × PcSide × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (s1, s2, n1, n2, acc, r) args => ⨆ (a1 : ℕ) (mk1 : ℕ) (wl1 : ℕ) (rk1 : ℕ)
      (a2 : ℕ) (mk2 : ℕ) (wl2 : ℕ) (rk2 : ℕ) (out : ℕ),
    ⌜args = [a1, mk1, wl1, rk1, s1.K, a2, mk2, wl2, rk2, s2.K, n1, n2, out, acc.length] ∧
      s1.Bounded s2.K ∧ s2.Bounded s1.K ∧ n1 + n2 + s1.K + s2.K < 2 ^ w ∧
      a1 + 4 * s1.K < 2 ^ w ∧ a2 + 4 * s2.K < 2 ^ w ∧
      1 + 4 * (s1.K + s2.K) ≤ r ∧ out + acc.length + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a1 (tab s1.K s1.t0) * Assn.list (a1 + s1.K) (tab s1.K s1.t1) *
    Assn.list (a1 + s1.K + s1.K) (tab s1.K s1.t2) *
    Assn.list (a1 + s1.K + s1.K + s1.K) (tab s1.K s1.lb) * Assn.list mk1 (tab s1.K s1.mr) *
    Assn.list wl1 (tab s1.K s1.wl) * Assn.list rk1 (tab (s1.K + 1) s1.rk) *
    Assn.list a2 (tab s2.K s2.t0) * Assn.list (a2 + s2.K) (tab s2.K s2.t1) *
    Assn.list (a2 + s2.K + s2.K) (tab s2.K s2.t2) *
    Assn.list (a2 + s2.K + s2.K + s2.K) (tab s2.K s2.lb) * Assn.list mk2 (tab s2.K s2.mr) *
    Assn.list wl2 (tab s2.K s2.wl) * Assn.list rk2 (tab (s2.K + 1) s2.rk) *
    Assn.list out (acc ++ List.replicate r 0)
  post := fun (s1, s2, n1, n2, acc, r) args v => ⨆ (a1 : ℕ) (mk1 : ℕ) (wl1 : ℕ) (rk1 : ℕ)
      (a2 : ℕ) (mk2 : ℕ) (wl2 : ℕ) (rk2 : ℕ) (out : ℕ),
    ⌜args = [a1, mk1, wl1, rk1, s1.K, a2, mk2, wl2, rk2, s2.K, n1, n2, out, acc.length] ∧
      v = acc.length + (surfMapOut s1 s2 n1 n2).length⌝ *
    Assn.list a1 (tab s1.K s1.t0) * Assn.list (a1 + s1.K) (tab s1.K s1.t1) *
    Assn.list (a1 + s1.K + s1.K) (tab s1.K s1.t2) *
    Assn.list (a1 + s1.K + s1.K + s1.K) (tab s1.K s1.lb) * Assn.list mk1 (tab s1.K s1.mr) *
    Assn.list wl1 (tab s1.K s1.wl) * Assn.list rk1 (tab (s1.K + 1) s1.rk) *
    Assn.list a2 (tab s2.K s2.t0) * Assn.list (a2 + s2.K) (tab s2.K s2.t1) *
    Assn.list (a2 + s2.K + s2.K) (tab s2.K s2.t2) *
    Assn.list (a2 + s2.K + s2.K + s2.K) (tab s2.K s2.lb) * Assn.list mk2 (tab s2.K s2.mr) *
    Assn.list wl2 (tab s2.K s2.wl) * Assn.list rk2 (tab (s2.K + 1) s2.rk) *
    Assn.list out ((acc ++ surfMapOut s1 s2 n1 n2) ++
      List.replicate (r - (surfMapOut s1 s2 n1 n2).length) 0)

set_option maxHeartbeats 2000000 in
theorem pcEmitMap_meets {w : ℕ} {p : Program} {f emitA emitT2 emitL : ℕ}
    (hp : p.procs[f]? = some (pcEmitMap emitA emitT2 emitL))
    (hA : Meets w p emitA ((pcEmitASpec w).withCost fun x _ => 60 * x.2.2.2.2.1 + 20))
    (hT : Meets w p emitT2 ((pcEmitT2Spec w).withCost fun x _ => 80 * x.n + 20))
    (hL : Meets w p emitL ((pcEmitLSpec w).withCost fun x _ => 60 * x.2.2.2.1 + 20)) :
    Meets w p f ((pcEmitMapSpec w).withCost fun x _ => 300 * (x.1.K + x.2.1.K) + 300) := by
  sep_enter ⟨s1, s2, n1, n2, acc, r⟩ with hb1 hb2 hnw ha1 ha2 hr hout hw1
  obtain ⟨h10, h11, h12, h1w, h1r, h1m⟩ := hb1
  obtain ⟨h20, h21, h22, h2w, h2r, h2m⟩ := hb2
  have hc1 := surfCount_le (fun z => s1.mr z == 0) s1.K
  have hc2 := surfCount_le (fun z => s2.mr z == 0) s2.K
  sep_step
  rw [surf_set_acc acc (by wr_omega) (n1 + n2)]
  sep_step
  sep_step from (s1.t0, s1.mr, s1.rk, s1.K, s1.K, 0, acc ++ [n1 + n2], r - 1)
  subst hk
  sep_step from (s2.t0, s2.mr, s2.rk, s2.K, s2.K, n1, acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K)
  subst hk
  sep_step from (s1.t1, s1.mr, s1.rk, s1.K, s1.K, 0, acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K)
  subst hk
  sep_step from (s2.t1, s2.mr, s2.rk, s2.K, s2.K, n1, acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t1 z)) s1.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K)
  subst hk
  sep_step from (⟨s1.t2, s1.mr, s1.rk, s2.t2, s2.wl, s2.rk, s1.K, s2.K, s1.K, 0, n1,
    acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t1 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t1 z)) s2.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K⟩ : PcT2Idx)
  subst hk
  rw [surfT2_val]
  sep_step from (⟨s2.t2, s2.mr, s2.rk, s1.t2, s1.wl, s1.rk, s2.K, s1.K, s2.K, n1, 0,
    acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t1 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t1 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (surfT2Val s1 s2 0 n1) s1.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K⟩ : PcT2Idx)
  subst hk
  rw [surfT2_val]
  sep_step from (s1.lb, s1.mr, s1.K, s1.K, acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t1 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t1 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (surfT2Val s1 s2 0 n1) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (surfT2Val s2 s1 n1 0) s2.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K)
  subst hk
  sep_step from (s2.lb, s2.mr, s2.K, s2.K, acc ++ [n1 + n2] ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t0 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t0 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (fun z => 0 + s1.rk (s1.t1 z)) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (fun z => n1 + s2.rk (s2.t1 z)) s2.K ++
    surfEmit (fun z => s1.mr z == 0) (surfT2Val s1 s2 0 n1) s1.K ++
    surfEmit (fun z => s2.mr z == 0) (surfT2Val s2 s1 n1 0) s2.K ++
    surfEmit (fun z => s1.mr z == 0) s1.lb s1.K,
    r - 1 - surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K - surfCount (fun z => s2.mr z == 0) s2.K -
      surfCount (fun z => s1.mr z == 0) s1.K)
  subst hk
  sep_run
  all_goals first
    | (simp only [List.length_append, List.length_cons, List.length_nil, surfEmit_length,
        surfMapOut_length]; done)
    | (simp only [List.length_append, List.length_cons, List.length_nil, surfEmit_length,
        surfMapOut_length]; wr_omega)
    | (intro z; have := h2r z; wr_omega)
    | (intro z; have := h1r z; wr_omega)
    | (intro z; have := h12 z; wr_omega)
    | (intro z; have := h22 z; wr_omega)
    | (congr 1
       · simp [surfMapOut]
       · congr 1
         rw [surfMapOut_length]
         wr_omega)

/-! ## The words of the program are the words of the paste -/

/-- The side that `pcPrep` leaves for a map `N`, the flag `x` of its boundary cycle face, `m`
terminals and tables of size `K`. -/
noncomputable def surfSide (N : NodeMap) (x m K : ℕ) : PcSide where
  t0 := N.t0N
  t1 := N.t1N
  t2 := N.t2N
  lb := N.labN
  mr := surfMarkAt N.toMap x m
  wl := surfWalkAt N.toMap x m
  rk := fun z => if z ≤ K then surfCount (fun u => surfMarkAt N.toMap x m u == 0) z else 0
  K := K

theorem surf_exists_faceAt_iff {N : Map} (hN : N.IsClosed) (x : Fin N.F) (u : ℕ) :
    (∃ c < 2 * N.faceLength x, (N.faceAt x c).1 = u) ↔ ∃ h : u < N.F, N.SameFace x ⟨u, h⟩ := by
  constructor
  · rintro ⟨c, -, rfl⟩
    exact ⟨(N.faceAt x c).2, N.faceAt_sameFace x c⟩
  · rintro ⟨h, hs⟩
    obtain ⟨c, hc, hcz⟩ := Map.exists_faceAt hN x ⟨u, h⟩ hs
    exact ⟨c, hc, by rw [hcz]⟩

theorem surf_mark_beq {N : Map} (hN : N.IsClosed) (x : Fin N.F) {u : ℕ} (hu : u < N.F) :
    (surfMarkUpTo N x (N.faceLength x) u == 0) = N.outFace x u := by
  have hiff := surf_exists_faceAt_iff hN x u
  have ho := N.outFace_iff x ⟨u, hu⟩
  by_cases hs : N.SameFace x ⟨u, hu⟩
  · have hex : ∃ c < 2 * N.faceLength x, (N.faceAt x c).1 = u := hiff.mpr ⟨hu, hs⟩
    have h2 : N.outFace x u = false := by
      by_contra h
      exact (ho.mp (by simpa using h)) hs
    rw [h2, surfMarkUpTo, ite_eq_left hex]
    simp
  · have hex : ¬ ∃ c < 2 * N.faceLength x, (N.faceAt x c).1 = u :=
      fun h => hs (hiff.mp h).2
    rw [ho.mpr hs, surfMarkUpTo, ite_eq_right hex]
    rfl

theorem surf_mark_sub_one {N : Map} (hN : N.IsClosed) (x : Fin N.F) {u : ℕ} (hu : u < N.F)
    (hs : N.SameFace x ⟨u, hu⟩) :
    surfMarkUpTo N x (N.faceLength x) u - 1 = N.faceCode x u := by
  have hex : ∃ c < 2 * N.faceLength x, (N.faceAt x c).1 = u :=
    (surf_exists_faceAt_iff hN x u).mpr ⟨hu, hs⟩
  rw [surfMarkUpTo, ite_eq_left hex]
  wr_omega

theorem surfCount_congr {g g' : ℕ → Bool} {n : ℕ} (h : ∀ u < n, g u = g' u) :
    surfCount g n = surfCount g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [surfCount_succ, surfCount_succ, ih fun u hu => h u (by wr_omega), h n (by wr_omega)]

theorem surfCount_outFace_of_le (N : Map) (x : Fin N.F) {z : ℕ} (hz : N.F ≤ z) :
    surfCount (N.outFace x) z = surfCount (N.outFace x) N.F := by
  induction z, hz using Nat.le_induction with
  | base => rfl
  | succ z hz ih => rw [surfCount_succ, ih, Map.outFace_false_of_le N x hz]; simp

theorem surfEmit_congr {p q : ℕ → Bool} {g g' : ℕ → ℕ} {n : ℕ} (hpq : ∀ z < n, p z = q z)
    (hg : ∀ z < n, q z = true → g z = g' z) :
    surfEmit p g n = ((List.range n).filter q).map g' := by
  unfold surfEmit
  rw [List.filter_congr fun z hz => hpq z (List.mem_range.mp hz)]
  apply List.map_congr_left
  intro z hz
  rw [List.mem_filter, List.mem_range] at hz
  exact hg z hz.1 hz.2

theorem surf_t0N_le (M : Map) (z : ℕ) : M.t0N z ≤ M.F := by
  unfold Map.t0N
  split_ifs with h
  · exact (M.t0 ⟨z, h⟩).2.le
  · wr_omega

theorem surf_t1N_le (M : Map) (z : ℕ) : M.t1N z ≤ M.F := by
  unfold Map.t1N
  split_ifs with h
  · exact (M.t1 ⟨z, h⟩).2.le
  · wr_omega

theorem surf_t2N_lt (M : Map) {z : ℕ} (hz : z < M.F) : M.t2N z < M.F := by
  rw [Map.t2N, dite_eq_left hz]
  exact (M.t2 ⟨z, hz⟩).2

theorem surf_t2N_le (M : Map) (z : ℕ) : M.t2N z ≤ M.F := by
  unfold Map.t2N
  split_ifs with h
  · exact (M.t2 ⟨z, h⟩).2.le
  · wr_omega

/-- **The words of the program are the words of the paste.** For two closed maps with boundary cycle
faces of the same length `m`, the words that `pcEmitMap` writes from the sides that `pcPrep` leaves
are `NodeMap.pasteWords`. -/
theorem surfMapOut_eq {N₁ N₂ : NodeMap} (h1 : N₁.IsClosed) (h2 : N₂.IsClosed) (x₁ : Fin N₁.F)
    (x₂ : Fin N₂.F) {m K₁ K₂ : ℕ} (hL₁ : N₁.faceLength x₁ = m) (hL₂ : N₂.faceLength x₂ = m)
    (hK₁ : K₁ = N₁.F) (hK₂ : K₂ = N₂.F) :
    surfMapOut (surfSide N₁ x₁.1 m K₁) (surfSide N₂ x₂.1 m K₂)
      (surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) K₁)
      (surfCount (fun u => surfMarkAt N₂.toMap x₂.1 m u == 0) K₂) =
    NodeMap.pasteWords N₁ N₂ x₁ x₂ := by
  subst hK₁ hK₂
  have hmk₁ : surfMarkAt N₁.toMap x₁.1 m = surfMarkUpTo N₁.toMap x₁ (N₁.faceLength x₁) := by
    funext u
    rw [surfMarkAt, dite_eq_left x₁.2, hL₁]
  have hmk₂ : surfMarkAt N₂.toMap x₂.1 m = surfMarkUpTo N₂.toMap x₂ (N₂.faceLength x₂) := by
    funext u
    rw [surfMarkAt, dite_eq_left x₂.2, hL₂]
  have hP₁ : ∀ u < N₁.F, (surfMarkAt N₁.toMap x₁.1 m u == 0) = N₁.outFace x₁ u := fun u hu => by
    rw [hmk₁]; exact surf_mark_beq h1 x₁ hu
  have hP₂ : ∀ u < N₂.F, (surfMarkAt N₂.toMap x₂.1 m u == 0) = N₂.outFace x₂ u := fun u hu => by
    rw [hmk₂]; exact surf_mark_beq h2 x₂ hu
  have hC₁ : ∀ z ≤ N₁.F, surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) z =
      surfCount (N₁.outFace x₁) z := fun z hz => surfCount_congr fun u hu => hP₁ u (by wr_omega)
  have hC₂ : ∀ z ≤ N₂.F, surfCount (fun u => surfMarkAt N₂.toMap x₂.1 m u == 0) z =
      surfCount (N₂.outFace x₂) z := fun z hz => surfCount_congr fun u hu => hP₂ u (by wr_omega)
  have hn1 := hC₁ N₁.F le_rfl
  have hn2 := hC₂ N₂.F le_rfl
  have hrk₁ : ∀ z ≤ N₁.F, 0 + (if z ≤ N₁.F then
      surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) z else 0) =
      NodeMap.pasteInLN N₁ x₁ z := fun z hz => by
    rw [ite_eq_left hz, hC₁ z hz, Nat.zero_add]
    rfl
  have hrk₂ : ∀ z ≤ N₂.F, surfCount (N₁.outFace x₁) N₁.F + (if z ≤ N₂.F then
      surfCount (fun u => surfMarkAt N₂.toMap x₂.1 m u == 0) z else 0) =
      NodeMap.pasteInRN N₁ N₂ x₁ x₂ z := fun z hz => by
    rw [ite_eq_left hz, hC₂ z hz]
    rfl
  have hwl₁ : ∀ c < 2 * m, surfWalkAt N₁.toMap x₁.1 m c = (N₁.faceAt x₁ c).1 := fun c hc => by
    rw [surfWalkAt, dite_eq_left x₁.2, surfWalkUpTo, ite_eq_left hc]
  have hwl₂ : ∀ c < 2 * m, surfWalkAt N₂.toMap x₂.1 m c = (N₂.faceAt x₂ c).1 := fun c hc => by
    rw [surfWalkAt, dite_eq_left x₂.2, surfWalkUpTo, ite_eq_left hc]
  have hT1 : ∀ z < N₁.F, N₁.outFace x₁ z = true →
      surfT2Val (surfSide N₁ x₁.1 m N₁.F) (surfSide N₂ x₂.1 m N₂.F) 0
        (surfCount (N₁.outFace x₁) N₁.F) z = NodeMap.pasteT2L N₁ N₂ x₁ x₂ z := by
    intro z hz _
    have hy := surf_t2N_lt N₁.toMap hz
    by_cases ho : N₁.outFace x₁ (N₁.t2N z) = true
    · have h0 : surfMarkAt N₁.toMap x₁.1 m (N₁.t2N z) = 0 := by
        have := hP₁ _ hy
        rw [ho] at this
        simpa using this
      simp only [surfT2Val, surfSide, NodeMap.pasteT2L, h0, ho, ↓reduceIte]
      exact hrk₁ _ hy.le
    · have hs : N₁.SameFace x₁ ⟨_, hy⟩ := by
        by_contra h
        exact ho ((N₁.outFace_iff x₁ ⟨_, hy⟩).mpr h)
      have h0 : surfMarkAt N₁.toMap x₁.1 m (N₁.t2N z) ≠ 0 := by
        intro h
        have := hP₁ _ hy
        rw [h] at this
        exact ho (by simpa using this.symm)
      have hcode : surfMarkAt N₁.toMap x₁.1 m (N₁.t2N z) - 1 = N₁.faceCode x₁ (N₁.t2N z) := by
        rw [hmk₁]
        exact surf_mark_sub_one h1 x₁ hy hs
      have hc := (Map.faceCode_spec h1 x₁ ⟨_, hy⟩ hs).1
      simp only [surfT2Val, surfSide, NodeMap.pasteT2L, h0, ho, ↓reduceIte, hcode]
      rw [hwl₂ _ (by rw [← hL₁]; exact hc)]
      exact hrk₂ _ (surf_t2N_le _ _)
  have hT2 : ∀ z < N₂.F, N₂.outFace x₂ z = true →
      surfT2Val (surfSide N₂ x₂.1 m N₂.F) (surfSide N₁ x₁.1 m N₁.F)
        (surfCount (N₁.outFace x₁) N₁.F) 0 z = NodeMap.pasteT2R N₁ N₂ x₁ x₂ z := by
    intro z hz _
    have hy := surf_t2N_lt N₂.toMap hz
    by_cases ho : N₂.outFace x₂ (N₂.t2N z) = true
    · have h0 : surfMarkAt N₂.toMap x₂.1 m (N₂.t2N z) = 0 := by
        have := hP₂ _ hy
        rw [ho] at this
        simpa using this
      simp only [surfT2Val, surfSide, NodeMap.pasteT2R, h0, ho, ↓reduceIte]
      exact hrk₂ _ hy.le
    · have hs : N₂.SameFace x₂ ⟨_, hy⟩ := by
        by_contra h
        exact ho ((N₂.outFace_iff x₂ ⟨_, hy⟩).mpr h)
      have h0 : surfMarkAt N₂.toMap x₂.1 m (N₂.t2N z) ≠ 0 := by
        intro h
        have := hP₂ _ hy
        rw [h] at this
        exact ho (by simpa using this.symm)
      have hcode : surfMarkAt N₂.toMap x₂.1 m (N₂.t2N z) - 1 = N₂.faceCode x₂ (N₂.t2N z) := by
        rw [hmk₂]
        exact surf_mark_sub_one h2 x₂ hy hs
      have hc := (Map.faceCode_spec h2 x₂ ⟨_, hy⟩ hs).1
      simp only [surfT2Val, surfSide, NodeMap.pasteT2R, h0, ho, ↓reduceIte, hcode]
      rw [hwl₁ _ (by rw [← hL₂]; exact hc)]
      exact hrk₁ _ (surf_t2N_le _ _)
  unfold surfMapOut NodeMap.pasteWords
  rw [hn1, hn2]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg (_ :: ·) (congrArg₂ (· ++ ·) ?_ ?_)) (congrArg₂ (· ++ ·) ?_ ?_))
    (congrArg₂ (· ++ ·) ?_ ?_)) (congrArg₂ (· ++ ·) ?_ ?_)
  · exact surfEmit_congr hP₁ fun z _ _ => hrk₁ _ (surf_t0N_le _ _)
  · exact surfEmit_congr hP₂ fun z _ _ => hrk₂ _ (surf_t0N_le _ _)
  · exact surfEmit_congr hP₁ fun z _ _ => hrk₁ _ (surf_t1N_le _ _)
  · exact surfEmit_congr hP₂ fun z _ _ => hrk₂ _ (surf_t1N_le _ _)
  · exact surfEmit_congr hP₁ hT1
  · exact surfEmit_congr hP₂ hT2
  · exact surfEmit_congr hP₁ fun z _ _ => rfl
  · exact surfEmit_congr hP₂ fun z _ _ => rfl

/-! ## Reading the input -/

theorem surf_getD_drop {L A rest : List ℕ} {k : ℕ} (h : L.drop k = A ++ rest) {i : ℕ}
    (hi : i < A.length) : L.getD (k + i) 0 = A[i] := by
  have : L[k + i]? = some A[i] := by
    rw [← List.getElem?_drop, h, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, this]

/-- The words of a map with labels, followed by any words, in the form that `pcPrep` reads,
with each label `c` read as `lab c`. -/
theorem surf_mapWords {M : NodeMap} {rest vE : List ℕ} {mode : ℕ} (M' : NodeMap)
    (hF : M'.F = M.F) (h0 : ∀ i, M'.t0N i = M.t0N i) (h1 : ∀ i, M'.t1N i = M.t1N i)
    (h2 : ∀ i, M'.t2N i = M.t2N i)
    (hlab : ∀ i (hi : i < M.F), surfLab mode vE (labCode (M.lab ⟨i, hi⟩)) = M'.labN i) :
    SurfMapWords M' (M.encode ++ rest) vE mode := by
  wr_set T0 := List.ofFn fun x => (M.t0 x : ℕ)
  wr_set T1 := List.ofFn fun x => (M.t1 x : ℕ)
  wr_set T2 := List.ofFn fun x => (M.t2 x : ℕ)
  wr_set L := List.ofFn fun x => labCode (M.lab x)
  have e : M.encode ++ rest = M.F :: (T0 ++ (T1 ++ (T2 ++ (L ++ rest)))) := by
    simp [NodeMap.encode, Map.encode, T0, T1, T2, L]
  have l0 : T0.length = M.F := by simp [T0]
  have l1 : T1.length = M.F := by simp [T1]
  have l2 : T2.length = M.F := by simp [T2]
  have l3 : L.length = M.F := by simp [L]
  have d0 : (M.encode ++ rest).drop 1 = T0 ++ (T1 ++ (T2 ++ (L ++ rest))) := by rw [e]; rfl
  have d1 : (M.encode ++ rest).drop (1 + M.F) = T1 ++ (T2 ++ (L ++ rest)) := by
    rw [← List.drop_drop, d0, List.drop_left' l0]
  have d2 : (M.encode ++ rest).drop (1 + M.F + M.F) = T2 ++ (L ++ rest) := by
    rw [← List.drop_drop, d1, List.drop_left' l1]
  have d3 : (M.encode ++ rest).drop (1 + M.F + M.F + M.F) = L ++ rest := by
    rw [← List.drop_drop, d2, List.drop_left' l2]
  unfold SurfMapWords
  rw [hF]
  refine ⟨by rw [e]; rfl, by rw [e]; simp; wr_omega, fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [surf_getD_drop d0 (by wr_omega), h0, Map.t0N, dite_eq_left hi]
    simp [T0]
  · rw [surf_getD_drop d1 (by wr_omega), h1, Map.t1N, dite_eq_left hi]
    simp [T1]
  · rw [surf_getD_drop d2 (by wr_omega), h2, Map.t2N, dite_eq_left hi]
    simp [T2]
  · rw [surf_getD_drop d3 (by wr_omega), ← hlab i hi]
    simp [L]

theorem surf_encode_length (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  simp [NodeMap.encode, Map.encode]
  wr_omega

/-- The words of a surface rendition, read by the paste. -/
theorem surf_rwords (R : SurfaceRendition) (vE : List ℕ) :
    SurfMapWords R.map R.words vE 0 ∧ R.words.getD (1 + 4 * R.map.F) 0 = R.cells.length ∧
    R.words.drop (4 * R.map.F + 2) = R.cells.flatMap Cell.encode ++ [] := by
  have hl := surf_encode_length R.map
  have d : R.words.drop (1 + 4 * R.map.F) =
      [] ++ (R.cells.length :: R.cells.flatMap Cell.encode) := by
    rw [SurfaceRendition.words, List.drop_left' hl]
    rfl
  refine ⟨surf_mapWords R.map rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun i hi => ?_,
    ?_, ?_⟩
  · rw [NodeMap.labN, dite_eq_left hi]
    simp [surfLab]
  · rw [show 1 + 4 * R.map.F = 1 + 4 * R.map.F + 0 by rfl, surf_getD_drop (A := [R.cells.length])
      (rest := R.cells.flatMap Cell.encode) (by simpa using d) (by simp)]
    rfl
  · rw [show 4 * R.map.F + 2 = 1 + 4 * R.map.F + 1 by wr_omega, ← List.drop_drop, d]
    simp

/-- The words of a rendition in a disk, read by the paste, with the labels moved into `G`. -/
theorem surf_bwords (B : Rendition) (vE eE : List ℕ) :
    SurfMapWords (B.relabel (fun u => vE.getD u 0) (fun i => eE.getD i 0)).map B.encode vE 1 ∧
    B.encode.getD (1 + 4 * B.map.F) 0 = B.outer ∧
    B.encode.getD (2 + 4 * B.map.F) 0 = B.cells.length ∧
    B.encode.drop (4 * B.map.F + 3) = B.cells.flatMap Cell.encode ++ [B.center] := by
  have hl := surf_encode_length B.map
  have d : B.encode.drop (1 + 4 * B.map.F) =
      [B.outer, B.cells.length] ++ (B.cells.flatMap Cell.encode ++ [B.center]) := by
    rw [Rendition.encode, List.append_assoc, List.drop_left' hl]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Rendition.encode, List.append_assoc]
    refine surf_mapWords (M := B.map) _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun i hi => ?_
    rw [NodeMap.labN, dite_eq_left (show i < (B.relabel _ _).map.F from hi)]
    simp only [Rendition.relabel]
    cases B.map.lab ⟨i, hi⟩ with
    | none => rfl
    | some v => simp [labCode, surfLab]
  · rw [show 1 + 4 * B.map.F = 1 + 4 * B.map.F + 0 by rfl, surf_getD_drop d (by simp)]
    rfl
  · rw [show 2 + 4 * B.map.F = 1 + 4 * B.map.F + 1 by wr_omega, surf_getD_drop d (by simp)]
    rfl
  · rw [show 4 * B.map.F + 3 = 1 + 4 * B.map.F + 2 by wr_omega, ← List.drop_drop, d]
    simp

/-! ## The whole output -/

theorem surf_hostOut_eq (cells : List Cell) (i₀ : ℕ) (fm : ℕ → ℕ) :
    surfHostOut cells i₀ fm cells.length =
      ((cells.eraseIdx i₀).map fun c => (⟨c.ports, c.verts, c.edges, fm c.face⟩ : Cell)).flatMap
        Cell.encode := by
  rw [surfHostOut, List.take_length, List.flatMap_map]
  rfl

theorem surf_childOut_eq (B : Rendition) (vE eE : List ℕ) (cm : ℕ → ℕ) :
    surfChildOut B.cells vE eE cm B.cells.length =
      ((B.relabel (fun u => vE.getD u 0) (fun i => eE.getD i 0)).cells.map
        fun c => (⟨c.ports, c.verts, c.edges, cm c.face⟩ : Cell)).flatMap Cell.encode := by
  rw [surfChildOut, List.take_length]
  simp only [Rendition.relabel, List.map_map, List.flatMap_map]
  rfl

/-- **The words of the program are the words of the paste** (`cellPasteWords`). -/
theorem surf_paste_words {idx : CellPasteIdx} (hi : idx.i₀ < idx.R.cells.length)
    {cs₀ cs_c : List ℕ} {m K₁ K₂ : ℕ}
    (hx₁ : idx.R.map.F + 2 < (idx.R.map.rimFold cs₀).F)
    (hx₂ : idx.child.map.F + 2 < (idx.child.map.rimFold cs_c).F)
    (hc₁ : (idx.R.map.rimFold cs₀).IsClosed) (hc₂ : (idx.child.map.rimFold cs_c).IsClosed)
    (hL₁ : (idx.R.map.rimFold cs₀).faceLength ⟨_, hx₁⟩ = m)
    (hL₂ : (idx.child.map.rimFold cs_c).faceLength ⟨_, hx₂⟩ = m)
    (hK₁ : K₁ = (idx.R.map.rimFold cs₀).F) (hK₂ : K₂ = (idx.child.map.rimFold cs_c).F) :
    surfMapOut (surfSide (idx.R.map.rimFold cs₀) (idx.R.map.F + 2) m K₁)
        (surfSide (idx.child.map.rimFold cs_c) (idx.child.map.F + 2) m K₂)
        (surfCount (fun u => surfMarkAt (idx.R.map.rimFold cs₀).toMap (idx.R.map.F + 2) m u == 0)
          K₁)
        (surfCount (fun u => surfMarkAt (idx.child.map.rimFold cs_c).toMap (idx.child.map.F + 2)
          m u == 0) K₂) ++
      [idx.R.cells.length - 1 + idx.B.cells.length] ++
      surfHostOut idx.R.cells idx.i₀ (NodeMap.pasteInLN (idx.R.map.rimFold cs₀) ⟨_, hx₁⟩)
        idx.R.cells.length ++
      surfChildOut idx.B.cells idx.vEmb idx.eEmb
        (NodeMap.pasteInRN (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, hx₁⟩
          ⟨_, hx₂⟩) idx.B.cells.length =
    cellPasteWords idx cs₀ cs_c := by
  have hmap := surfMapOut_eq hc₁ hc₂ ⟨_, hx₁⟩ ⟨_, hx₂⟩ hL₁ hL₂ hK₁ hK₂
  simp only at hmap
  rw [hmap]
  unfold cellPasteWords
  rw [dite_eq_left ⟨hx₁, hx₂⟩, surf_hostOut_eq, surf_childOut_eq]
  simp only [SurfaceRendition.pasteCells, List.flatMap_append, List.length_append, List.length_map,
    List.length_eraseIdx_of_lt hi, List.append_assoc, List.singleton_append, CellPasteIdx.child]
  simp [Rendition.relabel]

theorem surf_faceCode_lt {N : Map} (x : Fin N.F) {z : ℕ}
    (h : ∃ c < 2 * N.faceLength x, (N.faceAt x c).1 = z) : N.faceCode x z < 2 * N.faceLength x := by
  have h' : ∃ c, c < 2 * N.faceLength x ∧ (N.faceAt x c).1 = z := by
    obtain ⟨c, hc, hcz⟩ := h
    exact ⟨c, hc, hcz⟩
  rw [Map.faceCode, dite_eq_left h']
  exact (Nat.find_spec h').1

/-- The side that `pcPrep` leaves meets the bounds of `pcEmitMap`. -/
theorem surfSide_bounded {N : NodeMap} {x : Fin N.F} {m Ko : ℕ} (hL : N.faceLength x = m)
    (hKo : 2 * m ≤ Ko) : (surfSide N x.1 m N.F).Bounded Ko := by
  have hF : 0 < N.F := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2
  refine ⟨fun z => surf_t0N_le _ z, fun z => surf_t1N_le _ z, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z => ?_⟩
  · show N.t2N z < N.F
    by_cases hz : z < N.F
    · exact surf_t2N_lt _ hz
    · rw [surf_t2N_of_le _ (by wr_omega)]
      exact hF
  · show surfWalkAt N.toMap x.1 m z < N.F
    rw [surfWalkAt, dite_eq_left x.2, surfWalkUpTo]
    split_ifs
    · exact (N.faceAt x z).2
    · exact hF
  · show (if z ≤ N.F then surfCount _ z else 0) ≤ N.F
    split_ifs with hz
    · exact (surfCount_le _ z).trans hz
    · wr_omega
  · show surfMarkAt N.toMap x.1 m z ≤ Ko
    rw [surfMarkAt, dite_eq_left x.2, Fin.eta, surfMarkUpTo]
    split_ifs with h
    · rw [← hL] at h
      have := surf_faceCode_lt x h
      wr_omega
    · wr_omega

/-! ## Bounds on the words -/

theorem surf_le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem surf_foldl_max_le {l : List ℕ} {B : ℕ} (h : ∀ v ∈ l, v ≤ B) {a : ℕ} (ha : a ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons b t ih =>
    simp only [List.foldl_cons]
    exact ih (fun v hv => h v (by simp [hv])) (max_le ha (h b (by simp)))

theorem surf_le_foldl_max {l : List ℕ} {v : ℕ} (h : v ∈ l) (a : ℕ) : v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∀ c, max a v ≤ c → v ≤ c := fun c hc => (le_max_right a v).trans hc
      exact this _ (surf_foldl_mono t (max a v))
    · exact ih h _
where
  surf_foldl_mono (t : List ℕ) (a : ℕ) : a ≤ t.foldl max a := by
    induction t generalizing a with
    | nil => exact le_rfl
    | cons b t ih => exact (le_max_left a b).trans (ih _)

theorem CellPasteIdx.lab_le_labBound (idx : CellPasteIdx) {x : Fin idx.R.map.F} {v : ℕ}
    (h : idx.R.map.lab x = some v) : v + 1 ≤ idx.labBound :=
  surf_le_foldr_max (List.mem_append_left _ (List.mem_ofFn.mpr ⟨x, by simp [h, labCode]⟩))

theorem CellPasteIdx.vEmb_le_labBound (idx : CellPasteIdx) {v : ℕ} (h : v ∈ idx.vEmb) :
    v + 1 ≤ idx.labBound :=
  surf_le_foldr_max (List.mem_append_right _ (List.mem_map.mpr ⟨v, h, rfl⟩))


/-- Every vertex that appears around a face of the map of `R` is below `labBound`. -/
theorem CellPasteIdx.port_le_labBound (idx : CellPasteIdx) (hR : idx.R.map.IsClosed)
    {f : Fin idx.R.map.F} {ω : List ℕ} (happ : idx.R.map.AppearsAround f ω) {v : ℕ}
    (hv : v ∈ ω) : v + 1 ≤ idx.labBound := by
  obtain ⟨cs, f₂, ix, -, -, -, -, hlab, -⟩ := happ.exists_isRimCorners hR
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact idx.lab_le_labBound (hlab ⟨j, hj⟩)

/-- After the boundary cycle through corners of a face (`NodeMap.rimFold_simple`), the flag `F + 2`
is a flag of the new map, the new map is closed, and the face of that flag has one corner for
each terminal. -/
theorem surf_rim_facts {M : NodeMap} (hM : M.IsValid) {f₀ : Fin M.F} {ω : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) {cs : List ℕ} (hcs : M.IsRimCorners f₀ ω cs) :
    ∃ hx : M.F + 2 < (M.rimFold cs).F,
      (M.rimFold cs).IsClosed ∧ (M.rimFold cs).faceLength ⟨_, hx⟩ = ω.length := by
  obtain ⟨-, r, -, hr, hv, -, -, -, -, -, -, hfl, -⟩ := NodeMap.rimFold_simple hM h4 hnd hcs
  have hx : M.F + 2 < (M.rimFold cs).F := hr ▸ r.2
  refine ⟨hx, hv.1, ?_⟩
  rw [show (⟨M.F + 2, hx⟩ : Fin (M.rimFold cs).F) = r from Fin.ext hr.symm]
  exact hfl

/-- A list right after a block makes a longer block. -/
theorem surf_list_after {P : Assn} {a n b : ℕ} {l : List ℕ} (hP : P ≤ Assn.block a n)
    (hb : b = a + n) : P * Assn.list b l ≤ Assn.block a (n + l.length) := by
  subst hb
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le hP (Assn.list_le_block rfl)

/-- A block right after a block makes a longer block. -/
theorem surf_block_after {P : Assn} {a n b k : ℕ} (hP : P ≤ Assn.block a n)
    (hb : b = a + n) : P * Assn.block b k ≤ Assn.block a (n + k) := by
  subst hb
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le hP le_rfl

/-- The free cells after `out` as the empty list of words written, then zeros. -/
theorem surf_free_acc (out r : ℕ) :
    Assn.free out r = Assn.list out ([] ++ List.replicate r 0) := rfl


/-- The two words of the header. -/
theorem surf_free_two (hp : ℕ) : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Assn.free_succ, Assn.free_succ, Assn.free_zero, mul_one]

/-- Each cell takes at least four words. -/
theorem surf_cells_length_le (cells : List Cell) :
    4 * cells.length ≤ (cells.flatMap Cell.encode).length := by
  induction cells with
  | nil => simp
  | cons c t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Cell.encode, encList]
    wr_omega

/-- The words of the cells of the host other than `i₀` are at most the words of all its cells. -/
theorem surfHostOut_length_le (cells : List Cell) (i₀ : ℕ) (fm : ℕ → ℕ) :
    (surfHostOut cells i₀ fm cells.length).length ≤ (cells.flatMap Cell.encode).length := by
  have e : ∀ l : List Cell,
      (l.flatMap fun c => (surfMoveFace fm c).encode).length = (l.flatMap Cell.encode).length := by
    intro l
    induction l with
    | nil => rfl
    | cons c t ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
      simp [surfMoveFace, Cell.encode]
  rw [surfHostOut, List.take_length, e]
  exact ((List.eraseIdx_sublist _ _).flatMap _).length_le

/-- The words of the cells of the child, moved into `G`, are as many as the words of its cells. -/
theorem surfChildOut_length (cells : List Cell) (vE eE : List ℕ) (cm : ℕ → ℕ) :
    (surfChildOut cells vE eE cm cells.length).length = (cells.flatMap Cell.encode).length := by
  rw [surfChildOut, List.take_length]
  induction cells with
  | nil => rfl
  | cons c t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
    simp [surfChildCell, Cell.encode, encList]

/-- The ranks that `pcPrep` leaves count the flags off the boundary cycle face: they agree with the
number `surfCount (N.outFace x)` of a flag in the pasted map up to `N.F`, and that number stays the
same from `N.F` on. -/
theorem surf_rank_eq {N : NodeMap} (h : N.IsClosed) (x : Fin N.F) {m : ℕ}
    (hL : N.faceLength x = m) :
    (∀ z ≤ N.F, surfCount (fun u => surfMarkAt N.toMap x.1 m u == 0) z =
      surfCount (N.outFace x) z) ∧
    ∀ z, N.F ≤ z → surfCount (N.outFace x) z =
      surfCount (fun u => surfMarkAt N.toMap x.1 m u == 0) N.F := by
  have hmk : surfMarkAt N.toMap x.1 m = surfMarkUpTo N.toMap x (N.faceLength x) := by
    funext u
    rw [surfMarkAt, dite_eq_left x.2, hL]
  have hC : ∀ z ≤ N.F, surfCount (fun u => surfMarkAt N.toMap x.1 m u == 0) z =
      surfCount (N.outFace x) z := fun z hz => surfCount_congr fun u hu => by
    rw [hmk]; exact surf_mark_beq h x (by wr_omega)
  exact ⟨hC, fun z hz => (surfCount_outFace_of_le N.toMap x hz).trans (hC _ le_rfl).symm⟩

/-! ## The program of the paste -/

theorem surf_getElem_of_getD {W : List ℕ} {q q' v : ℕ} (h : W.getD q 0 = v) (hq : q' = q)
    (hl : q' < W.length) : W[q'] = v := by
  subst hq
  rw [← h, List.getD_eq_getElem _ _ hl]


end MinorDecomp
