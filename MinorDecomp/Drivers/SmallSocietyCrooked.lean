module

public import MinorDecomp.Drivers.SmallSocietyProperList
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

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

/-- Write each endpoint's first position in the society vertex list, or the society vertex count on
a miss. -/
wram_def writeEndPositions (findWord : ℕ) (a, n, e, k, d) {
  for i in 0 .. k {
    v := mem[e + i]
    pos := findWord(a, n, v)
    mem[d + i] := pos
  }
  return 0
}

/-- The output list records the positions used by `ConsecutiveIn` in Section 4. -/
def writeEndPositionsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (Ω, ends, old) args => ⨆ (a : ℕ) (e : ℕ) (d : ℕ),
    ⌜args = [a, Ω.length, e, ends.length, d] ∧ old.length = ends.length ∧
      a + Ω.length < 2 ^ w ∧ e + ends.length < 2 ^ w ∧ d + old.length < 2 ^ w ∧
      1 < 2 ^ w ∧ Ω.Nodup⌝ *
    Assn.list a Ω * Assn.list e ends * Assn.list d old *
    $ (((20 * Ω.length + 120) * ends.length + 40 : ℕ) : ℤ)
  post := fun (Ω, ends, _) args r => ⨆ (a : ℕ) (e : ℕ) (d : ℕ),
    ⌜args = [a, Ω.length, e, ends.length, d] ∧ r = 0⌝ *
    Assn.list a Ω * Assn.list e ends * Assn.list d (ends.map Ω.idxOf)

private theorem findResult_eq_idxOf_of_nodup {xs : List ℕ} {v r : ℕ}
    (hnd : xs.Nodup) (hle : r ≤ xs.length) (hbefore : ∀ j < r, xs.getD j 0 ≠ v)
    (hat : r < xs.length → xs.getD r 0 = v) : r = xs.idxOf v := by
  by_cases hr : r < xs.length
  · have he := hat hr
    rw [List.getD_eq_getElem _ _ hr] at he
    rw [← he, hnd.idxOf_getElem r hr]
  · have hEq : r = xs.length := by wr_omega
    have hn : v ∉ xs := by
      intro hm
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hm
      exact hbefore j (by wr_omega) ((List.getD_eq_getElem _ _ hj).trans hjv)
    exact hEq.trans (List.idxOf_eq_length_iff.mpr hn).symm

/-- The Word-RAM position list agrees with the logical list of indices. -/
theorem writeEndPositions_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (writeEndPositions findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (writeEndPositionsSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨Ω, ends, old⟩ with hlen ha he hd hw hnd
  let idxs := ends.map Ω.idxOf
  have hi : idxs.length = ends.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, Ω.length, e, ends.length, d, i, r.1, r.2],
      i ≤ ends.length, (20 * Ω.length + 100) * (ends.length - i) + 5,
      [Assn.list a Ω, Assn.list e ends, Assn.list d (idxs.take i ++ old.drop i)]⟩)
    with ⟨oldV, oldPos⟩
  · have hid : i < idxs.length := by wr_omega
    have hbuf : (idxs.take i ++ old.drop i).length = ends.length := by
      simp only [List.length_append, List.length_take, List.length_drop, hi, hlen,
        Nat.min_eq_left (by wr_omega : i ≤ ends.length)]
      wr_omega
    sep_step
    sep_step from (Ω, ends[i]) with hle hbefore hat
    have hpos := findResult_eq_idxOf_of_nodup hnd hle hbefore hat
    sep_run
    apply set_take_append_drop hid (by wr_omega)
    simp [idxs, hpos]
  · have hf : idxs.take ends.length ++ old.drop ends.length = idxs := by
      rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    sep_apply congrArg (Assn.list d) hf
    sep_run

/-- Check both arcs for each path using the position array. -/
wram_def checkedCrookedEnds (separated : ℕ) (a, n, k) {
  for i in 0 .. k {
    u := mem[a + (i + i)]
    v := mem[a + (i + i + 1)]
    ok := separated(a, n, u, v)
    if ok == 0 { return 0 }
  }
  return 1
}

/-- The endpoint array is written by `writeEndPositions`. The result decides
the crookedness condition of the transaction. -/
def checkedCrookedEndsSpec (w : ℕ) : Spec (List ℕ × Transaction) where
  pre := fun (Ω, T) args => ⨆ a : ℕ,
    ⌜args = [a, T.ends.length, T.paths.length] ∧ a + T.ends.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (T.ends.map Ω.idxOf) *
    $ (((220 * T.ends.length + 200) * T.paths.length + 40 : ℕ) : ℤ)
  post := fun (Ω, T) args r => ⨆ a : ℕ,
    ⌜args = [a, T.ends.length, T.paths.length] ∧ r ≤ 1 ∧ (r = 1 ↔ T.IsCrooked Ω)⌝ *
    Assn.list a (T.ends.map Ω.idxOf)

/-- The loop accepts precisely when none of the paths has consecutive ends. -/
theorem checkedCrookedEnds_meets {w : ℕ} {p : Program} {f separated : ℕ}
    (hp : p.procs[f]? = some (checkedCrookedEnds separated))
    (hSep : Meets w p separated (checkedEndsSeparatedSpec w)) :
    Meets w p f (checkedCrookedEndsSpec w) := by
  sep_enter ⟨Ω, T⟩ with ha hw
  let idxs := T.ends.map Ω.idxOf
  have hLen := pathEnds_length T.paths
  change T.ends.length = 2 * T.paths.length at hLen
  have hidx : idxs.length = T.ends.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, T.ends.length, T.paths.length, i, r.1, r.2.1, r.2.2],
      i ≤ T.paths.length ∧ (∀ j < i, ∀ hj : j < T.paths.length,
        ¬ ConsecutiveIn Ω T.ends T.paths[j].first T.paths[j].last),
      (220 * T.ends.length + 170) * (T.paths.length - i) + 5,
      [Assn.list a idxs]⟩) with ⟨oldU, oldV, oldOk⟩
  · have hu : idxs[i + i]'(by wr_omega) = Ω.idxOf T.paths[i].first := by
      simp only [idxs, List.getElem_map, pathEnds_get_first T.paths hhi]
    have hv : idxs[i + i + 1]'(by wr_omega) = Ω.idxOf T.paths[i].last := by
      simp only [idxs, List.getElem_map, pathEnds_get_last T.paths hhi]
    sep_step
    sep_step
    sep_step from (Ω, T.ends, T.paths[i].first, T.paths[i].last)
    have hOk : ok = 1 ↔ ¬ ConsecutiveIn Ω T.ends T.paths[i].first T.paths[i].last := by assumption
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (T.paths.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 220 * T.ends.length + 170 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by
        have := hOk.mpr (hall _ (List.getElem_mem hhi))
        wr_omega⟩
    · sep_run
      intro j hj hj'
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 j hlt hj'
      · exact hOk.mp (by wr_omega)
  · sep_run
    refine ⟨fun _ P hP => ?_, fun _ => rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hP
    exact hinv_1 j (by wr_omega) hj

end MinorDecomp
