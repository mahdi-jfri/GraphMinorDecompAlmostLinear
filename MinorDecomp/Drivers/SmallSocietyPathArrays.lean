module

public import MinorDecomp.Drivers.SmallSocietyProperList
import WordRAM.Sep.Tactic

/-!
# Collecting the vertices and ends of a transaction

The checker keeps the candidate in its own buffer. It collects the
vertices for a disjointness scan and the paired ends for the cyclic
order tests.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Collect the path vertices and endpoint pairs in two separate arrays. -/
wram_def collectPathArrays (layout copyPath : ℕ) (a, n, k, b, e) {
  pos := 0
  used := 0
  for i in 0 .. k {
    next := layout(a, n, pos)
    count := copyPath(a + pos, b + used, e + 2 * i)
    used := used + count
    pos := next
  }
  return used
}

/-- The output arrays hold the concatenated path vertices and the paired endpoints. -/
def collectPathArraysSpec (w : ℕ) : Spec (List Path) where
  pre := fun ps args => ⨆ (a : ℕ) (b : ℕ) (e : ℕ),
    let words := ps.flatMap Path.encode
    let verts := ps.flatMap Path.verts
    ⌜args = [a, words.length, ps.length, b, e] ∧
      a + words.length < 2 ^ w ∧ b + verts.length < 2 ^ w ∧ e + 2 * ps.length < 2 ^ w ∧
      2 < 2 ^ w ∧ (∀ P ∈ ps, P.edges.length + 1 = P.verts.length)⌝ *
    Assn.list a words * Assn.block b verts.length * Assn.block e (2 * ps.length) *
    $ (((17 * words.length + 550) * ps.length + 50 : ℕ) : ℤ)
  post := fun ps args r => ⨆ (a : ℕ) (b : ℕ) (e : ℕ),
    let words := ps.flatMap Path.encode
    let verts := ps.flatMap Path.verts
    ⌜args = [a, words.length, ps.length, b, e] ∧ r = verts.length⌝ *
    Assn.list a words * Assn.list b verts * Assn.list e (Transaction.mk ps).ends

private theorem flatMap_split_at {α β : Type} (l : List α) (F : α → List β) {i : ℕ}
    (hi : i < l.length) :
    l.flatMap F = (l.take i).flatMap F ++ (F l[i] ++ (l.drop (i + 1)).flatMap F) := by
  have h := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons hi] at h
  simpa only [List.flatMap_append, List.flatMap_cons] using congrArg (List.flatMap F) h.symm

private theorem flatMap_take_succ {α β : Type} (l : List α) (F : α → List β) {i : ℕ}
    (hi : i < l.length) : (l.take (i + 1)).flatMap F = (l.take i).flatMap F ++ F l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- There are two entries in the encoded end list for each path. -/
theorem pathEnds_length (ps : List Path) : (Transaction.mk ps).ends.length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    change ([P.first, P.last] ++ (Transaction.mk ps).ends).length = 2 * (P :: ps).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    wr_omega

private theorem pathEnds_eq_edgeCells (ps : List Path) :
    (Transaction.mk ps).ends = edgeCells (ps.map fun P => (P.first, P.last)) := by
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    change [P.first, P.last] ++ (Transaction.mk ps).ends =
      [P.first, P.last] ++ edgeCells (ps.map fun P => (P.first, P.last))
    rw [ih]

/-- The even word of each pair is the first vertex of the corresponding path. -/
theorem pathEnds_get_first (ps : List Path) {i : ℕ} (hi : i < ps.length) :
    (Transaction.mk ps).ends[i + i]'(by rw [pathEnds_length]; wr_omega) = ps[i].first := by
  have h : i < (ps.map fun P => (P.first, P.last)).length := by simpa using hi
  have hh := edgeCells_getElem_fst h (by rw [length_edgeCells]; simp; wr_omega)
  rw [List.getD_eq_getElem _ _ h] at hh
  simpa only [← pathEnds_eq_edgeCells, List.getElem_map] using hh

/-- The odd word of each pair is the last vertex of the corresponding path. -/
theorem pathEnds_get_last (ps : List Path) {i : ℕ} (hi : i < ps.length) :
    (Transaction.mk ps).ends[i + i + 1]'(by rw [pathEnds_length]; wr_omega) = ps[i].last := by
  have h : i < (ps.map fun P => (P.first, P.last)).length := by simpa using hi
  have hh := edgeCells_getElem_snd h (by rw [length_edgeCells]; simp; wr_omega)
  rw [List.getD_eq_getElem _ _ h] at hh
  simpa only [← pathEnds_eq_edgeCells, List.getElem_map] using hh

private theorem block_split_suffix (a total written amount : ℕ) (h : written + amount ≤ total) :
    Assn.block (a + written) (total - written) =
      Assn.block (a + written) amount * Assn.block (a + (written + amount)) (total - (written + amount)) := by
  have hcount : total - written = amount + (total - (written + amount)) := by wr_omega
  rw [hcount, Assn.block_add, Nat.add_assoc]

/-- The collection scan preserves the candidate and builds both arrays in order. -/
theorem collectPathArrays_meets {w : ℕ} {p : Program} {f layout copyPath : ℕ}
    (hp : p.procs[f]? = some (collectPathArrays layout copyPath))
    (hLayout : Meets w p layout (checkedPathEndSpec w))
    (hCopy : Meets w p copyPath (copyPathVerticesEndsSpec w)) :
    Meets w p f (collectPathArraysSpec w) := by
  sep_enter ps with ha hb he hw hShape
  let words := ps.flatMap Path.encode
  let allVerts := ps.flatMap Path.verts
  let wordPref (i : ℕ) := (ps.take i).flatMap Path.encode
  let vertPref (i : ℕ) := (ps.take i).flatMap Path.verts
  let endPref (i : ℕ) := (Transaction.mk (ps.take i)).ends
  let round := 17 * words.length + 530
  change a + words.length < 2 ^ w at ha
  change b + allVerts.length < 2 ^ w at hb
  sep_step
  sep_step
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, words.length, ps.length, b, e, (wordPref i).length,
        (vertPref i).length, i, r.1, r.2], i ≤ ps.length,
      round * (ps.length - i) + 5,
      [Assn.list a words,
        Assn.list b (vertPref i),
        Assn.block (b + (vertPref i).length) (allVerts.length - (vertPref i).length),
        Assn.list e (endPref i), Assn.block (e + 2 * i) (2 * ps.length - 2 * i)]⟩)
    with ⟨oldNext, oldCount⟩
  · let P := ps[i]
    let suffix := (ps.drop (i + 1)).flatMap Path.encode
    have hwords := flatMap_split_at ps Path.encode hhi
    change words = wordPref i ++ (P.encode ++ suffix) at hwords
    have hv := flatMap_split_at ps Path.verts hhi
    change allVerts = vertPref i ++ (P.verts ++ (ps.drop (i + 1)).flatMap Path.verts) at hv
    have hj : (wordPref (i + 1)).length = (wordPref i).length + P.encode.length := by
      show ((ps.take (i + 1)).flatMap Path.encode).length = _
      rw [flatMap_take_succ ps Path.encode hhi, List.length_append]
    have hvNext : vertPref (i + 1) = vertPref i ++ P.verts := flatMap_take_succ ps Path.verts hhi
    have heNext : endPref (i + 1) = endPref i ++ [P.first, P.last] :=
      flatMap_take_succ ps (fun P => [P.first, P.last]) hhi
    have heLen : (endPref i).length = 2 * i := by
      change (Transaction.mk (ps.take i)).ends.length = _
      rw [pathEnds_length, List.length_take, Nat.min_eq_left hinv]
    have hshape : P.edges.length + 1 = P.verts.length := hShape P (List.getElem_mem hhi)
    have hplen : P.encode.length = P.verts.length + P.edges.length + 2 := by
      simp only [Path.encode, encList, List.length_append, List.length_cons]
      wr_omega
    have hwlen := congrArg List.length hwords
    have hvlen := congrArg List.length hv
    simp only [List.length_append] at hwlen hvlen
    have hdrop : words.drop (wordPref i).length = P.encode ++ suffix := by rw [hwords]; simp
    have hoff := (checkedPathEndOffset_eq_iff (xs := words) (i := (wordPref i).length)
      (e := (wordPref (i + 1)).length) (by wr_omega)).mpr ⟨P, suffix, hdrop, hshape, hj⟩
    have hsplit : Assn.list a words =
        Assn.list a (wordPref i) * Assn.list (a + (wordPref i).length) (encList P.verts) *
          Assn.list (a + ((wordPref i).length + (encList P.verts).length)) (encList P.edges ++ suffix) := by
      rw [hwords, Path.encode, List.append_assoc, Assn.list_append, Assn.list_append,
        Nat.add_assoc, mul_assoc]
    have hsplitV := block_split_suffix b allVerts.length (vertPref i).length P.verts.length (by wr_omega)
    have hsplitE := block_split_suffix e (2 * ps.length) (2 * i) 2 (by wr_omega)
    sep_step from (words, (wordPref i).length) with hNext
    change next = checkedPathEndOffset words (wordPref i).length at hNext
    rw [hoff] at hNext
    sep_apply hsplit
    sep_apply hsplitV
    sep_apply hsplitE
    sep_step from P with hCount
    sep_apply hsplit.symm
    have joinV : Assn.list b (vertPref i) * Assn.list (b + (vertPref i).length) P.verts =
        Assn.list b (vertPref (i + 1)) := by rw [hvNext, Assn.list_append]
    have joinE : Assn.list e (endPref i) * Assn.list (e + 2 * i) [P.first, P.last] =
        Assn.list e (endPref (i + 1)) := by rw [heNext, Assn.list_append, heLen]
    sep_apply joinV
    sep_apply joinE
    have hVertLen : (vertPref (i + 1)).length = (vertPref i).length + P.verts.length := by
      rw [hvNext, List.length_append]
    sep_run
  · have hv : vertPref ps.length = allVerts := by simp [vertPref, allVerts]
    have he' : endPref ps.length = (Transaction.mk ps).ends := by simp [endPref]
    sep_apply congrArg (Assn.list b) hv
    sep_apply congrArg (Assn.list e) he'
    sep_run
    all_goals simp [hv, allVerts]
    sep_entail
  have hv0 : vertPref 0 = [] := rfl
  have he0 : endPref 0 = [] := rfl
  simp only [hv0, he0, List.length_nil, Nat.add_zero, Nat.sub_zero,
    Assn.list_nil, one_mul, mul_one, allVerts]
  sep_entail
  dsimp only [round, words]
  push_cast
  wr_nlinarith only [show (0 : ℤ) ≤ ps.length by positivity]

end MinorDecomp
