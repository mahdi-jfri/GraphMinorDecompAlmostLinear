module

public import MinorDecomp.Wall.Lemma131AlgoConst
public import MinorDecomp.Wall.Lemma131Math
public import MinorDecomp.Surface.Lemma101Contracts
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The output words of Lemma 13.1: the starts of the cells

The entry of Lemma 13.1 (`lemma131Spec`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) writes its output as
`lemma131Words Zl i₀ vs es cyl R`: the list of parts `[Zl, [i₀], vs, es, cyl, R.map.encode]`
followed by one part for each cell of `R` (`encParts`). Before the parts come their starts. The
starts of the first six parts follow from their lengths. The starts of the cells need the length of
each cell, which the program reads from the words `R.encode` of the collapsed rendition.

This file has the facts about these words, and the loop `c1eStarts` that writes the starts of
the cells (`c1eStarts_meets`). The procedure that writes all the words is in
`Lemma131AlgoEmitProc.lean`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

/-! ## The words -/

@[expose] public section

/-- The number of words of the first `j` cells of `cs`. -/
def c1eOff (cs : List Cell) (j : ℕ) : ℕ := ((cs.take j).flatMap Cell.encode).length

end

/-- The words of a map with labels: `4F + 1` of them. -/
public theorem c1e_nodeMap_encode_length (M : NodeMap) : M.encode.length = 4 * M.F + 1 := by
  simp only [NodeMap.encode, Map.encode, List.length_append, List.length_cons, List.length_ofFn]
  wr_omega

/-- The words of a cell: its three lists with their lengths, then its face. -/
public theorem c1e_cell_encode_length (c : Cell) :
    c.encode.length = 4 + c.ports.length + c.verts.length + c.edges.length := by
  simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-- The three lengths in the words of a cell. -/
public theorem c1e_enc_getD (c : Cell) :
    c.encode.getD 0 0 = c.ports.length ∧
    c.encode.getD (1 + c.ports.length) 0 = c.verts.length ∧
    c.encode.getD (2 + c.ports.length + c.verts.length) 0 = c.edges.length := by
  unfold Cell.encode encList
  simp only [List.append_assoc]
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_cons, show 1 + c.ports.length - (c.ports.length + 1) = 0 by wr_omega]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; wr_omega), List.getD_append_right _ _ _ _
      (by simp; wr_omega)]
    simp only [List.length_cons, show 2 + c.ports.length + c.verts.length - (c.ports.length + 1) -
      (c.verts.length + 1) = 0 by wr_omega]
    simp

/-- The cell `j` of `cs` in the words of all cells: its three lengths are at the offsets
`0`, `1 + |ports|` and `2 + |ports| + |verts|` from its start `c1eOff cs j`, and the next cell
starts after its `4 + |ports| + |verts| + |edges|` words. -/
public theorem c1e_cell_at (cs : List Cell) {j : ℕ} (hj : j < cs.length) :
    (cs.flatMap Cell.encode).getD (c1eOff cs j) 0 = cs[j].ports.length ∧
    (cs.flatMap Cell.encode).getD (c1eOff cs j + 1 + cs[j].ports.length) 0 =
      cs[j].verts.length ∧
    (cs.flatMap Cell.encode).getD (c1eOff cs j + 2 + cs[j].ports.length + cs[j].verts.length) 0 =
      cs[j].edges.length ∧
    c1eOff cs (j + 1) =
      c1eOff cs j + 4 + cs[j].ports.length + cs[j].verts.length + cs[j].edges.length ∧
    c1eOff cs (j + 1) ≤ (cs.flatMap Cell.encode).length := by
  have e : cs.take j ++ (cs[j] :: cs.drop (j + 1)) = cs := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hsplit : cs.flatMap Cell.encode =
      (cs.take j).flatMap Cell.encode ++
        (cs[j].encode ++ (cs.drop (j + 1)).flatMap Cell.encode) := by
    calc cs.flatMap Cell.encode =
          (cs.take j ++ (cs[j] :: cs.drop (j + 1))).flatMap Cell.encode := by
          rw [e]
      _ = _ := by simp only [List.flatMap_append, List.flatMap_cons]
  have htake' : cs.take (j + 1) = cs.take j ++ [cs[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  have htake : (cs.take (j + 1)).flatMap Cell.encode =
      (cs.take j).flatMap Cell.encode ++ cs[j].encode := by
    rw [htake', List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlen := c1e_cell_encode_length cs[j]
  have hoff : c1eOff cs (j + 1) = c1eOff cs j + cs[j].encode.length := by
    simp only [c1eOff, htake, List.length_append]
  have hget : ∀ t < cs[j].encode.length,
      (cs.flatMap Cell.encode).getD (c1eOff cs j + t) 0 = cs[j].encode.getD t 0 := by
    intro t ht
    rw [hsplit, List.getD_append_right _ _ _ _ (by simp [c1eOff]), List.getD_append _ _ _ _
      (by simp only [c1eOff]; wr_omega)]
    congr 1
    simp [c1eOff]
  obtain ⟨g0, g1, g2⟩ := c1e_enc_getD cs[j]
  refine ⟨?_, ?_, ?_, by rw [hoff, hlen]; wr_omega, ?_⟩
  · have := hget 0 (by wr_omega)
    rw [Nat.add_zero] at this
    rw [this, g0]
  · rw [Nat.add_assoc, hget _ (by wr_omega), g1]
  · rw [show c1eOff cs j + 2 + cs[j].ports.length + cs[j].verts.length =
      c1eOff cs j + (2 + cs[j].ports.length + cs[j].verts.length) by wr_omega, hget _ (by wr_omega), g2]
  · rw [hsplit, hoff]
    simp [c1eOff]

/-- The start of part `j` of the cells, read from `partStarts`. -/
public theorem c1e_partStarts_take (s : ℕ) (cs : List Cell) {j : ℕ} (hj : j < cs.length + 1) :
    (partStarts s (cs.map Cell.encode)).take (j + 1) =
      (partStarts s (cs.map Cell.encode)).take j ++ [s + c1eOff cs j] := by
  have hl := partStarts_length s (cs.map Cell.encode)
  rw [List.length_map] at hl
  rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
  congr 2
  have h := partStarts_getD s (cs.map Cell.encode) (i := j) (by simp; wr_omega)
  rw [List.getD_eq_getElem _ 0 (by wr_omega)] at h
  rw [h, ← List.map_take]
  simp [c1eOff, List.length_flatMap, Function.comp_def]

/-- The output words of Lemma 13.1, split at the starts of their parts. -/
public theorem c1e_words_eq (Zl : List ℕ) (i₀ : ℕ) (vs es cyl : List ℕ) (R : SurfaceRendition) :
    lemma131Words Zl i₀ vs es cyl R =
      [R.cells.length + 6, R.cells.length + 6 + 2, R.cells.length + 6 + 2 + Zl.length,
        R.cells.length + 6 + 2 + Zl.length + 1,
        R.cells.length + 6 + 2 + Zl.length + 1 + vs.length,
        R.cells.length + 6 + 2 + Zl.length + 1 + vs.length + es.length,
        R.cells.length + 6 + 2 + Zl.length + 1 + vs.length + es.length + cyl.length] ++
      (partStarts (R.cells.length + 6 + 2 + Zl.length + 1 + vs.length + es.length + cyl.length +
          R.map.encode.length) (R.cells.map Cell.encode) ++
        (Zl ++ ([i₀] ++ (vs ++ (es ++ (cyl ++ (R.map.encode ++
          R.cells.flatMap Cell.encode))))))) := by
  simp only [lemma131Words, encParts, List.cons_append, List.nil_append, partStarts,
    List.length_cons, List.length_map, List.length_nil, List.flatten_cons]
  rw [show R.cells.length + 1 + 1 + 1 + 1 + 1 + 1 = R.cells.length + 6 by wr_omega, Nat.zero_add]
  rfl

/-- The number of output words of Lemma 13.1. -/
public theorem c1e_words_length (Zl : List ℕ) (i₀ : ℕ) (vs es cyl : List ℕ)
    (R : SurfaceRendition) :
    (lemma131Words Zl i₀ vs es cyl R).length =
      R.cells.length + 8 + Zl.length + vs.length + es.length + cyl.length + R.encode.length := by
  rw [c1e_words_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, partStarts_length,
    List.length_map, SurfaceRendition.encode]
  wr_omega

/-- The words of a surface rendition: the map, the number of cells, then the cells. -/
public theorem c1e_encode_facts (R : SurfaceRendition) :
    R.encode.getD 0 0 = R.map.F ∧ R.encode.getD (4 * R.map.F + 1) 0 = R.cells.length ∧
    R.encode.length = 4 * R.map.F + 2 + (R.cells.flatMap Cell.encode).length ∧
    (R.encode.drop 0).take (4 * R.map.F + 1) = R.map.encode ∧
    (R.encode.drop (4 * R.map.F + 1 + 1)).take (R.encode.length - (4 * R.map.F + 1 + 1)) =
      R.cells.flatMap Cell.encode ∧
    ∀ i < (R.cells.flatMap Cell.encode).length,
      R.encode.getD (4 * R.map.F + 1 + 1 + i) 0 = (R.cells.flatMap Cell.encode).getD i 0 := by
  have hl := c1e_nodeMap_encode_length R.map
  refine ⟨by simp [SurfaceRendition.encode, NodeMap.encode, Map.encode], ?_, ?_, ?_, ?_, ?_⟩
  · unfold SurfaceRendition.encode
    rw [List.getD_append_right _ _ _ _ (by wr_omega), hl, Nat.sub_self, List.getD_cons_zero]
  · simp only [SurfaceRendition.encode, List.length_append, List.length_cons, hl]
    wr_omega
  · simp [SurfaceRendition.encode, ← hl]
  · have hlen : R.encode.length = 4 * R.map.F + 2 + (R.cells.flatMap Cell.encode).length := by
      simp only [SurfaceRendition.encode, List.length_append, List.length_cons, hl]
      wr_omega
    rw [hlen]
    unfold SurfaceRendition.encode
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; wr_omega), List.nil_append, hl,
      show 4 * R.map.F + 1 + 1 - (4 * R.map.F + 1) = 1 by wr_omega, List.drop_one, List.tail_cons,
      List.take_of_length_le (by wr_omega)]
  · intro i hi
    unfold SurfaceRendition.encode
    rw [List.getD_append_right _ _ _ _ (by wr_omega), hl,
      show 4 * R.map.F + 1 + 1 + i - (4 * R.map.F + 1) = i + 1 by wr_omega, List.getD_cons_succ]

/-! ## The starts of the cells -/

@[expose] public section

/-- For `j < nC`, write the start `s` of cell `j` at `d + j`, read the length of cell `j` from
the words at `rP + q`, and step `s` and `q` past the cell. Then write the end at `d + nC`. -/
wram_def c1eStarts (rP, q, nC, s, d) {
  for j in 0 .. nC {
    mem[d + j] := s
    a := mem[rP + q]
    b := mem[rP + q + 1 + a]
    c := mem[rP + q + 2 + a + b]
    s := s + 4 + a + b + c
    q := q + 4 + a + b + c
  }
  mem[d + nC] := s
  return 0
}

/-- The input of `c1eStarts`: the words `R` that hold the words of the cells `cs` from `q` on,
and the start `s` of the first cell. -/
structure C1eStartsIn where
  /-- The words that hold the cells. -/
  R : List ℕ
  /-- Where the words of the cells start in `R`. -/
  q : ℕ
  /-- The cells. -/
  cs : List Cell
  /-- The start of the first cell in the output. -/
  s : ℕ

/-- Word-RAM specification of `c1eStarts`.

* **Arguments:** `[rP, q, cs.length, s, d]`.
* **Precondition:** the words of the cells are in `R` from `q` on, and `cs.length + 1` free
  words are at `d`.
* **Postcondition:** `partStarts s (cs.map Cell.encode)` is at `d`. -/
def c1eStartsSpec (w : ℕ) : Spec C1eStartsIn where
  pre := fun x args => ⨆ (rP : ℕ) (d : ℕ),
    ⌜args = [rP, x.q, x.cs.length, x.s, d] ∧
      (∀ i < (x.cs.flatMap Cell.encode).length,
        x.R.getD (x.q + i) 0 = (x.cs.flatMap Cell.encode).getD i 0) ∧
      x.q + (x.cs.flatMap Cell.encode).length ≤ x.R.length ∧
      rP + x.R.length < 2 ^ w ∧ d + x.cs.length + 1 < 2 ^ w ∧
      x.s + (x.cs.flatMap Cell.encode).length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list rP x.R * Assn.free d (x.cs.length + 1)
  post := fun x args v => ⨆ (rP : ℕ) (d : ℕ),
    ⌜args = [rP, x.q, x.cs.length, x.s, d] ∧ v = 0⌝ *
    Assn.list rP x.R * Assn.list d (partStarts x.s (x.cs.map Cell.encode))

end

set_option maxHeartbeats 800000 in
/-- `c1eStarts` meets `c1eStartsSpec` in time `90 |cs| + 30`. -/
public theorem c1eStarts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some c1eStarts) :
    Meets w p f ((c1eStartsSpec w).withCost fun x _ => 90 * x.cs.length + 30) := by
  sep_enter ⟨R, q0, cs, s0⟩ with hR hqR hrw hdw hsw hw4
  wr_set n := cs.length with hn
  wr_set L := cs.map Cell.encode with hL
  have hPL : (partStarts s0 L).length = n + 1 := by rw [partStarts_length, hL, List.length_map]
  have hoffle : ∀ j ≤ n, c1eOff cs j ≤ (cs.flatMap Cell.encode).length := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [c1eOff]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by wr_omega⟩
      exact (c1e_cell_at cs (j := j') (by wr_omega)).2.2.2.2
  have hset : ∀ j < n + 1, ∀ v, v = s0 + c1eOff cs j →
      ((partStarts s0 L).take j ++ List.replicate (n + 1 - j) 0).set j v =
        (partStarts s0 L).take (j + 1) ++ List.replicate (n + 1 - (j + 1)) 0 := by
    intro j hj v hv
    have h1 := c1r_set_pref (pre := (partStarts s0 L).take j) (m := n + 1 - j) (v := v) (by wr_omega)
    rw [List.length_take, Nat.min_eq_left (by wr_omega)] at h1
    rw [h1, hv, hL, c1e_partStarts_take s0 cs (by wr_omega)]
    congr 2
  have hlenS : ∀ j ≤ n + 1,
      ((partStarts s0 L).take j ++ List.replicate (n + 1 - j) 0).length = n + 1 := by
    intro j hj
    simp only [List.length_append, List.length_take, List.length_replicate, hPL]
    wr_omega
  rw [c1r_free_eq, show List.replicate (n + 1) 0 =
    (partStarts s0 L).take 0 ++ List.replicate (n + 1 - 0) 0 by simp]
  sep_for (fun j (st : ℕ × ℕ × ℕ) =>
    ⟨[rP, q0 + c1eOff cs j, n, s0 + c1eOff cs j, d, j, st.1, st.2.1, st.2.2], j ≤ n,
     80 * (n - j) + 10,
     [Assn.list rP R, Assn.list d ((partStarts s0 L).take j ++ List.replicate (n + 1 - j) 0)]⟩)
    with ⟨a, b, c⟩
  · obtain ⟨hp, hv, he, hnext, hle⟩ := c1e_cell_at cs (j := j) (by wr_omega)
    have hl := hlenS j (by wr_omega)
    have hoj := hoffle j (by wr_omega)
    have hA : R.getD (q0 + c1eOff cs j) 0 = cs[j].ports.length := by
      rw [hR _ (by wr_omega), hp]
    have hB : R.getD (q0 + c1eOff cs j + 1 + cs[j].ports.length) 0 = cs[j].verts.length := by
      rw [show q0 + c1eOff cs j + 1 + cs[j].ports.length =
        q0 + (c1eOff cs j + 1 + cs[j].ports.length) by wr_omega, hR _ (by wr_omega), hv]
    have hC : R.getD (q0 + c1eOff cs j + 2 + cs[j].ports.length + cs[j].verts.length) 0 =
        cs[j].edges.length := by
      rw [show q0 + c1eOff cs j + 2 + cs[j].ports.length + cs[j].verts.length =
        q0 + (c1eOff cs j + 2 + cs[j].ports.length + cs[j].verts.length) by wr_omega,
        hR _ (by wr_omega), he]
    sep_step
    sep_step
    have ha : a_1 = cs[j].ports.length := by rw [ha_1, ← List.getD_eq_getElem _ 0, hA]
    subst ha
    sep_step
    have hb : b_1 = cs[j].verts.length := by
      rw [hb_1, ← List.getD_eq_getElem _ 0, show q0 + c1eOff cs j + cs[j].ports.length + 1 =
        q0 + c1eOff cs j + 1 + cs[j].ports.length by wr_omega, hB]
    subst hb
    sep_step
    have hc : c_1 = cs[j].edges.length := by
      rw [hc_1, ← List.getD_eq_getElem _ 0, show q0 + c1eOff cs j + cs[j].ports.length +
        cs[j].verts.length + 2 = q0 + c1eOff cs j + 2 + cs[j].ports.length + cs[j].verts.length
        by wr_omega, hC]
    subst hc
    sep_run
    exact hset j (by wr_omega) _ rfl
  · have hfin : ((partStarts s0 L).take n ++ List.replicate (n + 1 - n) 0).set n
        (s0 + c1eOff cs n) = partStarts s0 L := by
      rw [hset n (by wr_omega) _ rfl, Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_of_length_le (by wr_omega)]
    have hl := hlenS n (by wr_omega)
    have hon := hoffle n le_rfl
    sep_run

end MinorDecomp.Wall
