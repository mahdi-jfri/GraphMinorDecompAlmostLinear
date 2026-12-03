module

public import MinorDecomp.Drivers.SmallSocietyCellMember
import MinorDecomp.Drivers.SmallSocietyRenditionTail
import WordRAM.Sep.Tactic
import Mathlib.Data.List.Count

/-!
# Counting the cells containing a vertex or an edge

Scan the packed cell records. The count increases once for each record
whose ownership list contains the ID.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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

end MinorDecomp
