module

public import MinorDecomp.Drivers.SmallSocietyCells
public import MinorDecomp.Drivers.SmallSocietyPathList
public import MinorDecomp.Drivers.SmallSocietyCellMember
public import MinorDecomp.Drivers.SmallSocietyPackedCell
import WordRAM.Sep.Tactic
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Cursor after reading the declared number of rendition cells. -/
def checkedCellsEndOffset := checkedChunksEndOffset checkedCellEndOffset

/-- Read a list of cells by the common cursor procedure. -/
def checkedCellsEnd := checkedChunksEnd

/-- The cell-list cursor preserves the candidate buffer. -/
def checkedCellsEndSpec (w : ℕ) := checkedChunksEndSpec w 220 checkedCellEndOffset

/-- The verified cell reader supplies one step of the record-list scan. -/
theorem checkedCellsEnd_meets {w : ℕ} {p : Program} {f cellEnd : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (checkedCellsEnd cellEnd))
    (hCell : Meets w p cellEnd (checkedCellEndSpec w)) :
    Meets w p f (checkedCellsEndSpec w) := by
  apply checkedChunksEnd_meets hw hw hp
  simpa only [checkedChunkEndSpec, checkedCellEndSpec, Nat.cast_ofNat] using hCell

/-- A successful cell-list scan identifies exactly the declared cell records. -/
theorem checkedCellsEndOffset_eq_iff {xs : List ℕ} {start k e : ℕ} (hs : start ≠ 0) (he : e ≠ 0) :
    checkedCellsEndOffset xs start k = e ↔
      ∃ (cs : List Cell) (suffix : List ℕ),
        cs.length = k ∧ xs.drop start = cs.flatMap Cell.encode ++ suffix ∧
        e = start + (cs.flatMap Cell.encode).length := by
  induction k generalizing e with
  | zero =>
    constructor
    · intro h
      exact ⟨[], xs.drop start, rfl, rfl, h.symm⟩
    · rintro ⟨cs, _, hcs, _, hend⟩
      have hz : cs = [] := List.length_eq_zero_iff.mp hcs
      simpa [checkedCellsEndOffset, checkedChunksEndOffset, hz] using hend.symm
  | succ k ih =>
    let cursor := checkedCellsEndOffset xs start k
    change (if cursor = 0 then 0 else checkedCellEndOffset xs cursor) = e ↔ _
    constructor
    · intro h
      split at h
      · exact False.elim (he h.symm)
      · rename_i hcur
        obtain ⟨cs, rest, hlen, hprefix, hin⟩ := (ih hcur).mp rfl
        obtain ⟨c, suffix, hcell, hend⟩ := (checkedCellEndOffset_eq_iff he).mp h
        have hrest : xs.drop cursor = rest := by
          rw [hin, ← List.drop_drop, hprefix]
          simp
        have hr : rest = c.encode ++ suffix := hrest.symm.trans hcell
        refine ⟨cs ++ [c], suffix, by simp [hlen], ?_, ?_⟩
        · simp [hprefix, hr, List.append_assoc]
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append]
          wr_omega
    · rintro ⟨cs, suffix, hlen, hprefix, hend⟩
      rcases List.eq_nil_or_concat' cs with hnil | ⟨pref, c, rfl⟩
      · simp [hnil] at hlen
      · have hpLen : pref.length = k := by simpa using hlen
        have hp : xs.drop start = pref.flatMap Cell.encode ++ (c.encode ++ suffix) := by
          simpa [List.append_assoc] using hprefix
        have hcur : cursor = start + (pref.flatMap Cell.encode).length :=
          (ih (by wr_omega)).mpr ⟨pref, c.encode ++ suffix, hpLen, hp, rfl⟩
        have hr : xs.drop cursor = c.encode ++ suffix := by
          rw [hcur, ← List.drop_drop, hp]
          simp
        rw [ite_eq_right (show cursor ≠ 0 by wr_omega)]
        apply (checkedCellEndOffset_eq_iff he).mpr
        refine ⟨c, suffix, hr, ?_⟩
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append] at hend
        wr_omega

/-- Test for an outer flag, a cell list of the declared length, and exactly one center word. -/
wram_def checkedRenditionTail (cellsEnd : ℕ) (a, n, i) {
  if i < n { skip } else { return 0 }
  if n - i < 3 { return 0 }
  k := mem[a + (i + 1)]
  start := i + 2
  if n - start < k { return 0 }
  stop := cellsEnd(a, n, start, k)
  if stop == n - 1 { return 1 } else { return 0 }
}

/-- The part of the encoding that follows the node map (Section 4). -/
def isRenditionTail (out : List ℕ) (i : ℕ) : Prop :=
  ∃ outer center : ℕ, ∃ cs : List Cell,
    out.drop i = outer :: cs.length :: cs.flatMap Cell.encode ++ [center]

/-- The tail parser preserves the input and returns a bit specifying whether it found the stated layout. -/
def checkedRenditionTailSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (out, i) args => ⨆ a : ℕ,
    ⌜args = [a, out.length, i] ∧ a + out.length < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list a out * $ ((300 * out.length + 180 : ℕ) : ℤ)
  post := fun (out, i) args r => ⨆ a : ℕ,
    ⌜args = [a, out.length, i] ∧ r ≤ 1 ∧ (r = 1 ↔ isRenditionTail out i)⌝ *
    Assn.list a out

theorem cells_length_le_words (cs : List Cell) :
    cs.length ≤ (cs.flatMap Cell.encode).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hc : 0 < c.encode.length := by simp [Cell.encode]
    wr_omega

private theorem tail_layout {out : List ℕ} {i : ℕ} :
    isRenditionTail out i ↔
      i + 3 ≤ out.length ∧ out.getD (i + 1) 0 ≤ out.length - (i + 2) ∧
        checkedCellsEndOffset out (i + 2) (out.getD (i + 1) 0) = out.length - 1 := by
  constructor
  · rintro ⟨outer, center, cs, hc⟩
    have hlen : out.length - i = (cs.flatMap Cell.encode).length + 3 := by
      simpa only [List.length_drop, List.length_cons, List.length_append, List.length_nil,
        Nat.add_assoc] using congrArg List.length hc
    have hstart : i + 1 < out.length := by wr_omega
    have hc' : out.drop (i + 2) = cs.flatMap Cell.encode ++ [center] := by
      rw [← List.drop_drop, hc]
      rfl
    have hCount : out.getD (i + 1) 0 = cs.length := by
      rw [List.getD_eq_getElem _ _ hstart]
      have h := hc
      rw [List.drop_eq_getElem_cons (show i < out.length by wr_omega),
        List.drop_eq_getElem_cons hstart] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact h.2.1
    rw [hCount]
    refine ⟨by wr_omega, ?_, (checkedCellsEndOffset_eq_iff (by wr_omega) (by wr_omega)).mpr
      ⟨cs, [center], rfl, hc', by wr_omega⟩⟩
    have := cells_length_le_words cs
    wr_omega
  · rintro ⟨hi, _, hcells⟩
    obtain ⟨cs, suf, hcount, hc, hcur⟩ :=
      (checkedCellsEndOffset_eq_iff (by wr_omega) (by wr_omega)).mp hcells
    have hr : out.drop (out.length - 1) = suf := by
      rw [hcur, ← List.drop_drop, hc]
      simp
    have hlen : suf.length = 1 := by
      rw [← hr, List.length_drop]
      wr_omega
    obtain ⟨center, rfl⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨out.getD i 0, center, cs, ?_⟩
    rw [List.drop_eq_getElem_cons (show i < out.length by wr_omega),
      List.drop_eq_getElem_cons (show i + 1 < out.length by wr_omega), hc,
      List.getD_eq_getElem _ _ (show i < out.length by wr_omega), hcount,
      List.getD_eq_getElem _ _ (show i + 1 < out.length by wr_omega), List.cons_append, List.cons_append]

/-- The length guards and the cell-list cursor check the complete rendition suffix. -/
theorem checkedRenditionTail_meets {w : ℕ} {p : Program} {f cellsEnd : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionTail cellsEnd))
    (hCells : Meets w p cellsEnd (checkedCellsEndSpec w)) :
    Meets w p f (checkedRenditionTailSpec w) := by
  sep_enter ⟨out, i⟩ with hfit hw
  sep_step
  · sep_step
    sep_step
    · sep_run
      rw [tail_layout]
      wr_omega
    · sep_step
      have hcount : i + 1 < out.length := by wr_omega
      sep_step
      sep_step
      sep_step
      · sep_run
        rw [tail_layout, List.getD_eq_getElem _ _ hcount]
        wr_omega
      · sep_step
        subst k
        sep_step from (out, i + 2, out[i + 1])
        sep_run
        all_goals
          rw [tail_layout, List.getD_eq_getElem _ _ hcount]
          simp only [checkedCellsEndOffset, ← hstop]
          have hroom : i + 3 ≤ out.length := by
            rw [← Nat.sub_add_cancel (Nat.le_of_lt hcond), Nat.add_comm i 3]
            exact Nat.add_le_add_right hcond_1 i
          simp [hroom, hcond_2, hcond_3]
  · sep_run
    rw [tail_layout]
    wr_omega

/-- Number of cell records containing the given ID in the selected field. -/
def cellOwners (cs : List Cell) (key useEdges : ℕ) : ℕ :=
  cs.countP (fun C => decide (key ∈ cellMemberWords C useEdges))

/-- Keep the absolute input base fixed while advancing the cell cursor. -/
wram_def countCellOwners (member cellEnd : ℕ) (a, n, k, key, useEdges) {
  cursor := 0
  total := 0
  for i in 0 .. k {
    hit := member(a + cursor, key, useEdges)
    total := total + hit
    cursor := cellEnd(a, n, cursor)
  }
  return total
}

/-- The count preserves the packed array of cell records. -/
def countCellOwnersSpec (w : ℕ) : Spec (List Cell × ℕ × ℕ) where
  pre := fun (cs, key, useEdges) args => ⨆ a : ℕ,
    let words := cs.flatMap Cell.encode
    ⌜args = [a, words.length, cs.length, key, useEdges] ∧ a + words.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a words * $ (((20 * words.length + 600) * cs.length + 70 : ℕ) : ℤ)
  post := fun (cs, key, useEdges) args r => ⨆ a : ℕ,
    let words := cs.flatMap Cell.encode
    ⌜args = [a, words.length, cs.length, key, useEdges] ∧ r = cellOwners cs key useEdges⌝ *
    Assn.list a words

/-- Partition the encodings at a cell index and its successor. -/
theorem cells_encoding_split {cs : List Cell} {i : ℕ} (hi : i < cs.length) :
    cs.flatMap Cell.encode =
      (cs.take i).flatMap Cell.encode ++ cs[i].encode ++ ((cs.drop (i + 1)).flatMap Cell.encode) := by
  conv_lhs => rw [← List.take_append_drop i cs, List.flatMap_append]
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]

private theorem cellOwners_step {cs : List Cell} {i key useEdges : ℕ} (hi : i < cs.length)
    {hit : ℕ} (hbit : hit ≤ 1) (h : hit = 1 ↔ key ∈ cellMemberWords cs[i] useEdges) :
    cellOwners (cs.take (i + 1)) key useEdges = cellOwners (cs.take i) key useEdges + hit := by
  simp only [List.take_succ_eq_append_getElem hi, cellOwners, List.countP_append, List.countP_cons,
    List.countP_nil, Nat.zero_add]
  by_cases hm : key ∈ cellMemberWords cs[i] useEdges
  · have hh := h.mpr hm
    simp [hm, hh]
  · have hh : hit = 0 := by
      have := mt h.mp hm
      wr_omega
    simp [hm, hh]

/-- The cursor partitions the owned buffer before each call to the membership test. -/
theorem countCellOwners_meets {w : ℕ} {p : Program} {f member cellEnd : ℕ}
    (hp : p.procs[f]? = some (countCellOwners member cellEnd))
    (hMember : Meets w p member (checkedCellMemberSpec w))
    (hEnd : Meets w p cellEnd (checkedCellEndSpec w)) :
    Meets w p f (countCellOwnersSpec w) := by
  sep_enter ⟨cs, key, useEdges⟩ with ha hw
  let words := cs.flatMap Cell.encode
  change a + words.length < 2 ^ w at ha
  let pref (i : ℕ) := (cs.take i).flatMap Cell.encode
  sep_step
  sep_step
  sep_for (fun i (r : ℕ) =>
    ⟨[a, words.length, cs.length, key, useEdges, (pref i).length,
        cellOwners (cs.take i) key useEdges, i, r],
      i ≤ cs.length, (20 * words.length + 540) * (cs.length - i) + 5, [Assn.list a words]⟩) with oldHit
  · let C := cs[i]
    let suf := (cs.drop (i + 1)).flatMap Cell.encode
    have hwrd : words = pref i ++ C.encode ++ suf := cells_encoding_split hhi
    have hPrefix : pref (i + 1) = pref i ++ C.encode := by
      change (cs.take (i + 1)).flatMap Cell.encode = (cs.take i).flatMap Cell.encode ++ cs[i].encode
      rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append]
      simp
    have hExact : words.drop (pref i).length = C.encode ++ suf := by
      rw [hwrd, List.append_assoc]
      simp
    have hEndOffset : checkedCellEndOffset words (pref i).length = (pref (i + 1)).length :=
      (checkedCellEndOffset_eq_iff (by rw [hPrefix, List.length_append, cell_encode_length]; wr_omega)).mpr
        ⟨C, suf, hExact, by rw [hPrefix, List.length_append]⟩
    have hlen := congrArg List.length hwrd
    simp only [List.length_append] at hlen
    have hCnt : cellOwners (cs.take i) key useEdges ≤ i :=
      List.countP_le_length.trans (List.length_take_le _ _)
    have hwords : cs.length ≤ words.length := cells_length_le_words cs
    have hFit : i + 1 < 2 ^ w := by wr_omega
    have hSplit : Assn.list a words =
        Assn.list a (pref i) * Assn.list (a + (pref i).length) C.encode *
        Assn.list (a + ((pref i).length + C.encode.length)) suf := by
      conv_lhs => rw [hwrd, Assn.list_append, Assn.list_append, List.length_append]
    sep_apply hSplit
    sep_step from (C, key, useEdges)
    have hHit : hit ≤ 1 := by assumption
    have hMem : hit = 1 ↔ key ∈ cellMemberWords C useEdges := by assumption
    have hStep := cellOwners_step hhi hHit hMem
    sep_apply hSplit.symm
    sep_step
    sep_step from (words, (pref i).length)
  · have he : cs.take cs.length = cs := List.take_length
    sep_run
  all_goals simp [words]
  all_goals wr_nlinarith only [show (0 : ℤ) ≤ cs.length by positivity]

/-- A count of one singles out a cell index, including when two records have the same data. -/
theorem cellOwners_eq_one_iff (cs : List Cell) (key useEdges : ℕ) :
    cellOwners cs key useEdges = 1 ↔
      ∃ i : Fin cs.length, key ∈ cellMemberWords cs[i] useEdges ∧
        ∀ j : Fin cs.length, key ∈ cellMemberWords cs[j] useEdges → j = i := by
  let indexes := (List.finRange cs.length).filter fun i =>
    decide (key ∈ cellMemberWords cs[i] useEdges)
  have hnd : indexes.Nodup := (List.nodup_finRange _).filter _
  have hm (i : Fin cs.length) : i ∈ indexes.toFinset ↔ key ∈ cellMemberWords cs[i] useEdges := by
    simp [indexes]
  have hmap : (List.finRange cs.length).map (fun i => cs[i]) = cs := by
    apply List.ext_getElem
    · simp
    · simp
  have hcount : cellOwners cs key useEdges = indexes.length := by
    unfold cellOwners
    rw [show indexes.length = (List.finRange cs.length).countP (fun i =>
      decide (key ∈ cellMemberWords cs[i] useEdges)) from List.countP_eq_length_filter.symm]
    exact (congrArg (List.countP (fun C => decide (key ∈ cellMemberWords C useEdges))) hmap.symm).trans List.countP_map
  rw [hcount, ← List.toFinset_card_of_nodup hnd, Finset.card_eq_one_iff_existsUnique]
  simp only [ExistsUnique, hm]

/-- With the cell vertices in range, the two vertex coverage clauses of Section 4
are equivalent to having exactly one owner for each nonnode. -/
theorem Rendition.vertexCoverage_iff (S : Society) (R : Rendition)
    (hv : ∀ c ∈ R.cells, ∀ v ∈ c.verts, v < S.graph.n) :
    (∀ v < S.graph.n, ¬ R.map.IsNode v → cellOwners R.cells v 0 = 1) ↔
      (∀ v < S.graph.n, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
      (∀ i j : Fin R.cells.length, i ≠ j →
        ∀ v ∈ R.cells[i].verts, v ∈ R.cells[j].verts → R.map.IsNode v) := by
  have ho (v : ℕ) : cellOwners R.cells v 0 = 1 ↔
      ∃ i : Fin R.cells.length, v ∈ R.cells[i].verts ∧
        ∀ j : Fin R.cells.length, v ∈ R.cells[j].verts → j = i := by
    simpa [cellMemberWords] using cellOwners_eq_one_iff R.cells v 0
  classical
  constructor
  · intro h
    constructor
    · intro v hn
      by_cases hm : R.map.IsNode v
      · exact Or.inl hm
      · obtain ⟨i, hi, _⟩ := (ho v).mp (h v hn hm)
        exact Or.inr ⟨_, List.getElem_mem i.isLt, hi⟩
    · intro i j hij v hvi hvj
      by_contra hno
      obtain ⟨_, _, hu⟩ := (ho v).mp (h v (hv _ (List.getElem_mem i.isLt) _ hvi) hno)
      exact hij ((hu _ hvi).trans (hu _ hvj).symm)
  · rintro ⟨hcov, hdis⟩ v hn hno
    obtain ⟨c, hc, hvc⟩ := (hcov v hn).resolve_left hno
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    refine (ho v).mpr ⟨⟨i, hi⟩, hvc, fun j hj => ?_⟩
    by_contra hne
    exact hno (hdis j ⟨i, hi⟩ hne v hj hvc)

def renditionOwnerOK (M : NodeMap) (cs : List Cell) (key field : ℕ) : Prop :=
  (field = 0 ∧ M.IsNode key) ∨ cellOwners cs key field = 1

def renditionOwnerCost (M : NodeMap) (cs : List Cell) : ℕ :=
  (20 * (cs.flatMap Cell.encode).length + 600) * cs.length + 20 * M.F + 280

/-- Check one identifier, allowing nodes to be outside all cells. -/
wram_def checkedRenditionOwner (node count : ℕ) (lab, F, a, n, k, key, field) {
  if field == 0 {
    named := node(lab, F, key)
    if named == 1 { return 1 }
  }
  total := count(a, n, k, key, field)
  if total == 1 { return 1 } else { return 0 }
}

def checkedRenditionOwnerSpec (w : ℕ) : Spec (NodeMap × List Cell × ℕ × ℕ) where
  pre := fun (M, cs, key, field) args => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, key, field] ∧ lab + M.F < 2 ^ w ∧
      a + words.length < 2 ^ w ∧ key + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words *
    $ (renditionOwnerCost M cs : ℤ)
  post := fun (M, cs, key, field) args r => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, key, field] ∧ r ≤ 1 ∧
      (r = 1 ↔ renditionOwnerOK M cs key field)⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words

/-- The program accepts exactly the owner condition for the selected identifier. -/
theorem checkedRenditionOwner_meets {w : ℕ} {p : Program} {f node count : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionOwner node count))
    (hNode : Meets w p node (checkedIsNodeSpec w))
    (hCount : Meets w p count (countCellOwnersSpec w)) :
    Meets w p f (checkedRenditionOwnerSpec w) := by
  sep_enter ⟨M, cs, key, field⟩
  simp only [renditionOwnerCost]
  sep_step
  · sep_step
    sep_step from (M, key) with hbit hNamed
    sep_step
    · sep_run
      simp [renditionOwnerOK, hcond, hNamed.mp hcond_1]
    · have hn : ¬ M.IsNode key := fun hh => hcond_1 (hNamed.mpr hh)
      sep_step
      sep_step from (cs, key, field)
      sep_run <;> simp [renditionOwnerOK, hn, hcond_2]
  · sep_step
    sep_step from (cs, key, field)
    sep_run <;> simp [renditionOwnerOK, hcond, hcond_1]

/-- Check all graph identifiers of one kind, with a bound of `cap`. -/
wram_def checkedRenditionOwners (owner : ℕ) (lab, F, a, n, k, cap, field) {
  for i in 0 .. cap {
    good := owner(lab, F, a, n, k, i, field)
    if good == 0 { return 0 }
  }
  return 1
}

def checkedRenditionOwnersSpec (w : ℕ) : Spec (NodeMap × List Cell × ℕ × ℕ) where
  pre := fun (M, cs, cap, field) args => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, cap, field] ∧ lab + M.F < 2 ^ w ∧
      a + words.length < 2 ^ w ∧ cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words *
    $ (((renditionOwnerCost M cs + 50) * cap + 65 : ℕ) : ℤ)
  post := fun (M, cs, cap, field) args r => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, cap, field] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ i < cap, renditionOwnerOK M cs i field)⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words

/-- Verify the owner condition for every identifier below the graph size bound. -/
theorem checkedRenditionOwners_meets {w : ℕ} {p : Program} {f owner : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionOwners owner))
    (hOwner : Meets w p owner (checkedRenditionOwnerSpec w)) :
    Meets w p f (checkedRenditionOwnersSpec w) := by
  sep_enter ⟨M, cs, cap, field⟩
  let words := cs.flatMap Cell.encode
  let labs := List.ofFn fun i => labCode (M.lab i)
  sep_for (fun i (r : ℕ) =>
    ⟨[lab, M.F, a, words.length, cs.length, cap, field, i, r],
      i ≤ cap ∧ (∀ j < i, renditionOwnerOK M cs j field),
      (renditionOwnerCost M cs + 30) * (cap - i) + 5,
      [Assn.list lab labs, Assn.list a words]⟩) with old
  · sep_step from (M, cs, i, field) with hBit hGood
    sep_step
    · sep_run
      · -- enough credit remains for the early return
        have : (1 : ℤ) ≤ (cap : ℤ) - (i : ℤ) := by wr_omega
        wr_nlinarith
      · exact ⟨fun h => by wr_omega, fun h => by have := hGood.mpr (h i hhi); wr_omega⟩
    · sep_run
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with h | rfl
      · exact hinv_1 j h
      · exact hGood.mp (by wr_omega)
  · sep_run
    exact ⟨fun _ => hinv_1, fun _ => rfl⟩

end MinorDecomp
