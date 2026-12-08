module

public import MinorDecomp.Drivers.Contracts
public import WordRAM.Syntax
public import WordRAM.Std.Adjacency
import WordRAM.Sep.Tactic
public import WordRAM.Std.Search
import MinorDecomp.Wram.FastArithHook

/-!
# Checking small society answers

The checker reads the tagged output of Theorem 2.2. Length-prefixed
fields may be malformed, so check their bounds before using their lengths
to advance the parser.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- The small-society checker preserves the society and candidate and returns a bit
that is one exactly for a correct answer to Theorem 2.2. The scratch block can be
reused with arbitrary contents on the next call. -/
def smallSocietyCheckSpec (w d : ℕ) (T : ℕ → ℕ → ℕ → ℕ) :
    Spec (ℕ × Society × List ℕ) where
  pre := fun (q, S, out) args => ⨆ (a : ℕ) (b : ℕ) (h : ℕ),
    ⌜args = [q, a, S.encode.length, b, out.length, h] ∧ 4 ≤ q ∧ S.IsValid ∧
      a + S.encode.length < 2 ^ w ∧ b + out.length < 2 ^ w ∧
      h + smallSocietySpace d q (S.size + out.length) < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.list b out *
    Assn.block h (smallSocietySpace d q (S.size + out.length)) *
    $ (T q S.size out.length : ℤ)
  post := fun (q, S, out) args v => ⨆ (a : ℕ) (b : ℕ) (h : ℕ),
    ⌜args = [q, a, S.encode.length, b, out.length, h] ∧ v ≤ 1 ∧
      (v = 1 ↔ IsSocietyAnswer q S out)⌝ *
    Assn.list a S.encode * Assn.list b out *
    Assn.block h (smallSocietySpace d q (S.size + out.length))

/-- Read the list length at offset `i` and return the offset just past the list.
Return zero if the length word or the list is missing. -/
wram_def checkedListEnd (a, n, i) {
  if i < n {
    len := mem[a + i]
    next := i + 1
    rem := n - next
    if rem < len { return 0 } else { return next + len }
  } else { return 0 }
}

/-- Specification of one bounded read of an `encList` field. -/
def checkedListEndSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, i) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ a + xs.length < 2 ^ w⌝ *
    Assn.list a xs * $ 40
  post := fun (xs, i) args v => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧
      v = if i < xs.length ∧ xs.getD i 0 ≤ xs.length - (i + 1)
        then i + 1 + xs.getD i 0 else 0⌝ *
    Assn.list a xs

/-- The parser skips exactly the lists whose declared length fits in the buffer. -/
theorem checkedListEnd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some checkedListEnd) :
    Meets w p f (checkedListEndSpec w) := by
  sep_enter ⟨xs, i⟩
  sep_run
  all_goals simp_all only [List.getD_eq_getElem, ↓reduceIte, true_and]
  simp [Nat.not_le.mpr hcond_1]

/-- Skip the two lists of a path. Return zero when a field is missing or
the vertex count is not one more than the edge count. -/
wram_def checkedPathEnd (listEnd : ℕ) (a, n, i) {
  mid := listEnd(a, n, i)
  if mid == 0 { return 0 }
  endPos := listEnd(a, n, mid)
  if endPos == 0 { return 0 }
  verts := mid - i
  edges := endPos - mid
  if verts == edges + 1 { return endPos } else { return 0 }
}

/-- End offset of a length-prefixed field, with zero on a malformed field. -/
def checkedListEndOffset (xs : List ℕ) (i : ℕ) : ℕ :=
  if i < xs.length ∧ xs.getD i 0 ≤ xs.length - (i + 1)
  then i + 1 + xs.getD i 0 else 0

/-- End offset of a path whose two lists fit and have compatible lengths. -/
def checkedPathEndOffset (xs : List ℕ) (i : ℕ) : ℕ :=
  let mid := checkedListEndOffset xs i
  let endPos := checkedListEndOffset xs mid
  if mid ≠ 0 ∧ endPos ≠ 0 ∧ mid - i = endPos - mid + 1 then endPos else 0

/-- Specification of the path layout check. -/
def checkedPathEndSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, i) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ a + xs.length < 2 ^ w⌝ *
    Assn.list a xs * $ 200
  post := fun (xs, i) args v => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ v = checkedPathEndOffset xs i⌝ *
    Assn.list a xs

private theorem checkedListEndOffset_bounds {xs : List ℕ} {i : ℕ}
    (h : checkedListEndOffset xs i ≠ 0) :
    i < checkedListEndOffset xs i ∧ checkedListEndOffset xs i ≤ xs.length := by
  unfold checkedListEndOffset at *
  split at h
  · rename_i hc
    simp only [hc.1, hc.2, true_and, ↓reduceIte]
    have := hc.1
    have := hc.2
    wr_omega
  · contradiction

/-- The path layout check advances past both fields exactly when their lengths fit. -/
theorem checkedPathEnd_meets {w : ℕ} {p : Program} {f listEnd : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (checkedPathEnd listEnd))
    (hList : p.procs[listEnd]? = some checkedListEnd) :
    Meets w p f (checkedPathEndSpec w) := by
  have hcall := checkedListEnd_meets hw hList
  sep_enter ⟨xs, i⟩
  sep_step from (xs, i) with he
  change mid = checkedListEndOffset xs i at he
  sep_step
  · sep_run
    simp [checkedPathEndOffset, ← he, hcond]
  · sep_step
    sep_step from (xs, mid) with he'
    change endPos = checkedListEndOffset xs mid at he'
    sep_step
    · sep_run
      simp [checkedPathEndOffset, ← he, ← he', hcond, hcond_1]
    · have hm := checkedListEndOffset_bounds (he ▸ hcond)
      have hend := checkedListEndOffset_bounds (he' ▸ hcond_1)
      sep_run
      all_goals simp [checkedPathEndOffset, ← he, ← he', hcond, hcond_1, hcond_2]

/-- A successful list read gives exactly the encoding of its payload followed by
the unused suffix. The offset is measured in words from the start of `xs`. -/
theorem checkedListEndOffset_eq_iff {xs : List ℕ} {i e : ℕ} (he : e ≠ 0) :
    checkedListEndOffset xs i = e ↔
      ∃ payload suffix : List ℕ,
        xs.drop i = encList payload ++ suffix ∧ e = i + 1 + payload.length := by
  constructor
  · intro hend
    unfold checkedListEndOffset at hend
    split at hend
    · rename_i hc
      let payload := (xs.drop (i + 1)).take (xs.getD i 0)
      have hp : payload.length = xs.getD i 0 := by
        simp only [payload, List.length_take, List.length_drop, Nat.min_eq_left hc.2]
      refine ⟨payload, (xs.drop (i + 1)).drop payload.length, ?_, by wr_omega⟩
      rw [List.drop_eq_getElem_cons hc.1, encList, List.cons_append]
      apply congrArg₂ List.cons
      · exact (List.getD_eq_getElem _ _ hc.1).symm.trans hp.symm
      · simpa only [hp, payload] using
          (List.take_append_drop (xs.getD i 0) (xs.drop (i + 1))).symm
    · exact False.elim (he hend.symm)
  · rintro ⟨payload, suffix, hdrop, rfl⟩
    have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, encList, List.length_cons] at hlen
    have hi : i < xs.length := by wr_omega
    have hhead : xs.getD i 0 = payload.length := by
      rw [List.getD_eq_getElem _ _ hi]
      rw [List.drop_eq_getElem_cons hi, encList, List.cons_append] at hdrop
      exact (List.cons.inj hdrop).1
    have hb : payload.length ≤ xs.length - (i + 1) := by wr_omega
    simp only [checkedListEndOffset, hi, hhead, hb, and_self, ↓reduceIte]

private theorem drop_of_encoded_list {xs payload suffix : List ℕ} {i : ℕ}
    (h : xs.drop i = encList payload ++ suffix) :
    xs.drop (i + 1 + payload.length) = suffix := by
  have he : i + 1 + payload.length = i + (encList payload).length := by
    simp only [encList, List.length_cons]
    wr_omega
  rw [he, ← List.drop_drop, h]
  simp

/-- A successful path layout check consumes one encoded path with compatible list lengths. -/
theorem checkedPathEndOffset_eq_iff {xs : List ℕ} {i e : ℕ} (he : e ≠ 0) :
    checkedPathEndOffset xs i = e ↔
      ∃ P : Path, ∃ suffix : List ℕ, xs.drop i = P.encode ++ suffix ∧
        P.edges.length + 1 = P.verts.length ∧ e = i + P.encode.length := by
  wr_set mid := checkedListEndOffset xs i
  wr_set endPos := checkedListEndOffset xs mid
  change (if mid ≠ 0 ∧ endPos ≠ 0 ∧ mid - i = endPos - mid + 1
    then endPos else 0) = e ↔ _
  constructor
  · intro h
    split at h
    · rename_i hc
      obtain ⟨verts, rest, hverts, hm⟩ := (checkedListEndOffset_eq_iff hc.1).mp rfl
      obtain ⟨edges, suffix, hedges, hend⟩ :=
        (checkedListEndOffset_eq_iff hc.2.1).mp rfl
      have hrest := drop_of_encoded_list hverts
      rw [← hm, hedges] at hrest
      have hcompat := hc.2.2
      exact ⟨⟨verts, edges⟩, suffix,
        by rw [hverts, ← hrest]; simp [Path.encode, List.append_assoc],
        by change edges.length + 1 = verts.length; wr_omega, by simp only [Path.encode, encList, List.length_append, List.length_cons]; wr_omega⟩
    · exact False.elim (he h.symm)
  · rintro ⟨P, suffix, hp, hcompat, hlen⟩
    have hverts : xs.drop i = encList P.verts ++ (encList P.edges ++ suffix) := by
      simpa only [Path.encode, List.append_assoc] using hp
    have hm : mid = i + 1 + P.verts.length :=
      (checkedListEndOffset_eq_iff (by wr_omega)).mpr
        ⟨P.verts, encList P.edges ++ suffix, hverts, rfl⟩
    have hedges : xs.drop mid = encList P.edges ++ suffix := by
      rw [hm]
      exact drop_of_encoded_list hverts
    have hend : endPos = mid + 1 + P.edges.length :=
      (checkedListEndOffset_eq_iff (by wr_omega)).mpr ⟨P.edges, suffix, hedges, rfl⟩
    have hc : mid ≠ 0 ∧ endPos ≠ 0 ∧ mid - i = endPos - mid + 1 := by
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    split
    · simp only [Path.encode, encList, List.length_append, List.length_cons] at hlen
      wr_omega
    · contradiction

/-- Test whether edge number `j` exists and joins `u` and `v`. The edge array
starts at `a` and has `m` pairs. -/
wram_def checkedEdgeJoins (a, m, j, u, v) {
  if j < m {
    x := mem[a + (j + j)]
    y := mem[a + (j + j + 1)]
    if x == u {
      if y == v { return 1 }
    }
    if x == v {
      if y == u { return 1 }
    }
  }
  return 0
}

/-- Specification for checking one edge step of a candidate path. -/
def checkedEdgeJoinsSpec (w : ℕ) : Spec (Graph × ℕ × ℕ × ℕ) where
  pre := fun (G, j, u, v) args => ⨆ a : ℕ,
    ⌜args = [a, G.m, j, u, v] ∧ a + G.m + G.m < 2 ^ w⌝ *
    Assn.list a (edgeCells G.edges) * $ 80
  post := fun (G, j, u, v) args r => ⨆ a : ℕ,
    ⌜args = [a, G.m, j, u, v] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ hj : j < G.m, Joins (G.edge ⟨j, hj⟩) u v)⌝ *
    Assn.list a (edgeCells G.edges)

/-- The edge test checks the actual input edge identifier and both possible orientations. -/
theorem checkedEdgeJoins_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some checkedEdgeJoins) :
    Meets w p f (checkedEdgeJoinsSpec w) := by
  sep_enter ⟨G, j, u, v⟩
  sep_step
  · have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hx : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edge ⟨j, hcond⟩).1 := by
      rw [edgeCells_getElem_fst hcond, List.getD_eq_getElem _ _ hcond]
      rfl
    have hy : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edge ⟨j, hcond⟩).2 := by
      rw [edgeCells_getElem_snd hcond, List.getD_eq_getElem _ _ hcond]
      rfl
    sep_run
    all_goals simp_all [Joins]
  · sep_run

/-- Check each step of a path against the input edge array. -/
wram_def checkedPathEdges (edgeJoins : ℕ) (a, m, b, c, k) {
  for i in 0 .. k {
    j := mem[c + i]
    u := mem[b + i]
    v := mem[b + (i + 1)]
    ok := edgeJoins(a, m, j, u, v)
    if ok == 0 { return 0 }
  }
  return 1
}

/-- A step test for the path representation in Section 4. -/
def Path.EdgeStepValid (P : Path) (G : Graph) (i : ℕ) : Prop :=
  ∃ hj : P.edges.getD i 0 < G.m,
    Joins (G.edge ⟨P.edges.getD i 0, hj⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)

/-- The edge test preserves all three arrays and accepts exactly when each edge joins its
two consecutive path vertices. -/
def checkedPathEdgesSpec (w : ℕ) : Spec (Graph × Path) where
  pre := fun (G, P) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, G.m, b, c, P.edges.length] ∧ a + G.m + G.m < 2 ^ w ∧
      b + P.verts.length < 2 ^ w ∧ c + P.edges.length < 2 ^ w ∧
      P.edges.length + 1 = P.verts.length⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b P.verts * Assn.list c P.edges *
    $ ((150 * P.edges.length + 20 : ℕ) : ℤ)
  post := fun (G, P) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, G.m, b, c, P.edges.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ i < P.edges.length, P.EdgeStepValid G i)⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b P.verts * Assn.list c P.edges

/-- The edge-step loop accepts precisely when the input graph supplies every step. -/
theorem checkedPathEdges_meets {w : ℕ} {p : Program} {f edgeJoins : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (checkedPathEdges edgeJoins))
    (hEdge : p.procs[edgeJoins]? = some checkedEdgeJoins) :
    Meets w p f (checkedPathEdgesSpec w) := by
  have hcall := checkedEdgeJoins_meets hw hEdge
  sep_enter ⟨G, P⟩ with ha hb hc hlen
  sep_for (fun i (r : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[a, G.m, b, c, P.edges.length, i, r.1, r.2.1, r.2.2.1, r.2.2.2],
    i ≤ P.edges.length ∧ (∀ t < i, P.EdgeStepValid G t),
    140 * (P.edges.length - i) + 5,
    [Assn.list a (edgeCells G.edges), Assn.list b P.verts, Assn.list c P.edges]⟩)
    with ⟨oldJ, oldU, oldV, oldOk⟩
  · have hi : i < P.verts.length := by wr_omega
    have hi' : i + 1 < P.verts.length := by wr_omega
    sep_step
    sep_step
    sep_step
    sep_step from (G, P.edges[i], P.verts[i], P.verts[i + 1]) with _ _ _ hok hcorrect
    have hstep : ok = 1 ↔ P.EdgeStepValid G i := by
      simpa only [Path.EdgeStepValid, List.getD_eq_getElem _ _ hhi,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] using hcorrect
    sep_run
    · exact ⟨fun hEq => by wr_omega, fun hall => by have := hstep.mpr (hall i hhi); wr_omega⟩
    · intro t ht
      rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with ht' | rfl
      · exact hinv_1 t ht'
      · exact hstep.mp (by wr_omega)
  · sep_run
    exact ⟨fun _ i hi => hinv_1 i (by wr_omega), fun _ => rfl⟩

/-- Check that an array of vertex identifiers is in range and has no repetitions. -/
wram_def checkedVertices (findWord : ℕ) (a, n, cap) {
  for i in 0 .. n {
    x := mem[a + i]
    if x < cap {
      first := findWord(a, n, x)
      if first == i { skip } else { return 0 }
    } else { return 0 }
  }
  return 1
}

/-- Specification for checking vertex identifiers in a path or terminal list. -/
def checkedVerticesSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, cap) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, cap] ∧ a + xs.length < 2 ^ w⌝ *
    Assn.list a xs * $ (((20 * xs.length + 100) * xs.length + 20 : ℕ) : ℤ)
  post := fun (xs, cap) args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length, cap] ∧ r ≤ 1 ∧
      (r = 1 ↔ xs.Nodup ∧ ∀ x ∈ xs, x < cap)⌝ *
    Assn.list a xs

/-- Checking each first occurrence tests exactly the distinctness and range conditions. -/
theorem checkedVertices_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (checkedVertices findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedVerticesSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨xs, cap⟩
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, xs.length, cap, i, r.1, r.2],
      i ≤ xs.length ∧ ∀ t < i, xs.getD t 0 < cap ∧
        ∀ s < t, xs.getD s 0 ≠ xs.getD t 0,
      (20 * xs.length + 80) * (xs.length - i) + 5,
      [Assn.list a xs]⟩) with ⟨oldX, oldFirst⟩
  · have hg := List.getD_eq_getElem xs 0 hhi
    sep_step
    sep_step
    · sep_step from (xs, xs[i]) with hfirst hbefore hat
      have hle : first ≤ i := by
        by_contra! hn
        exact hbefore i hn hg
      sep_step
      · sep_run
        intro t ht
        rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with ht' | rfl
        · exact hinv_1 t ht'
        · exact ⟨hg ▸ hcond, fun s hs => hg ▸ hbefore s (by wr_omega)⟩
      · sep_run
        · have hd : (1 : ℤ) ≤ (xs.length : ℤ) - i := by wr_omega
          have hm := mul_le_mul_of_nonneg_left hd
            (show (0 : ℤ) ≤ 20 * xs.length + 80 by positivity)
          push_cast
          wr_linarith only [hm]
        refine ⟨fun hEq => by wr_omega, fun hall => False.elim ?_⟩
        have hlt : first < i := by wr_omega
        have hn := (List.pairwise_iff_getElem.mp hall.1) first i
          (lt_trans hlt hhi) hhi hlt
        exact hn ((List.getD_eq_getElem xs 0 (lt_trans hlt hhi)).symm.trans
          (hat (lt_trans hlt hhi)))
    · sep_run
      · have hd : (1 : ℤ) ≤ (xs.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 20 * xs.length + 80 by positivity)
        wr_linarith only [hm]
      exact ⟨fun hEq => by wr_omega, fun hall => False.elim ((Nat.not_lt.mpr hcond) (hall.2 _ (List.getElem_mem hhi)))⟩
  · sep_run
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => rfl⟩
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using
        (hinv_1 j (by wr_omega)).2 i hij
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simpa only [List.getD_eq_getElem _ _ hi] using (hinv_1 i (by wr_omega)).1

/-- Check a decoded path in the full graph. Its two array lengths have already
been checked by the path layout reader. -/
wram_def checkedGraphPath (vertexTest edgeTest : ℕ) (a, m, b, n, c, k, cap) {
  verticesOK := vertexTest(b, n, cap)
  if verticesOK == 0 { return 0 }
  edgesOK := edgeTest(a, m, b, c, k)
  return edgesOK
}

/-- Specification of the full-graph path check on decoded vertex and edge arrays. -/
def checkedGraphPathSpec (w : ℕ) : Spec (Graph × Path) where
  pre := fun (G, P) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, G.m, b, P.verts.length, c, P.edges.length, G.n] ∧
      a + G.m + G.m < 2 ^ w ∧ b + P.verts.length < 2 ^ w ∧
      c + P.edges.length < 2 ^ w ∧ P.edges.length + 1 = P.verts.length⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b P.verts * Assn.list c P.edges *
    $ ((((20 * P.verts.length + 100) * P.verts.length + 150 * P.edges.length) + 100 : ℕ) : ℤ)
  post := fun (G, P) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, G.m, b, P.verts.length, c, P.edges.length, G.n] ∧ r ≤ 1 ∧
      (r = 1 ↔ P.IsPathIn G {v | v < G.n} {j | j < G.m})⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b P.verts * Assn.list c P.edges

private theorem isPathIn_full_iff {G : Graph} {P : Path}
    (hlen : P.edges.length + 1 = P.verts.length) :
    P.IsPathIn G {v | v < G.n} {j | j < G.m} ↔
      (P.verts.Nodup ∧ ∀ v ∈ P.verts, v < G.n) ∧
        ∀ i < P.edges.length, P.EdgeStepValid G i := by
  constructor
  · rintro ⟨_, hnd, _, hverts, hsteps⟩
    refine ⟨⟨hnd, hverts⟩, fun i hi => ?_⟩
    obtain ⟨hj, _, hjoin⟩ := hsteps ⟨i, hi⟩
    simpa only [Path.EdgeStepValid, List.getD_eq_getElem _ _ hi] using
      (show ∃ hj : P.edges[i] < G.m, Joins (G.edge ⟨P.edges[i], hj⟩)
        (P.verts.getD i 0) (P.verts.getD (i + 1) 0) from ⟨hj, hjoin⟩)
  · rintro ⟨⟨hnd, hverts⟩, hsteps⟩
    have hne : P.verts ≠ [] := by
      intro hz
      simp [hz] at hlen
    refine ⟨hne, hnd, hlen, hverts, fun i => ?_⟩
    have hstep := hsteps i.val i.isLt
    simp only [Path.EdgeStepValid, List.getD_eq_getElem _ _ i.isLt] at hstep
    obtain ⟨hj, hjoin⟩ := hstep
    exact ⟨hj, hj, hjoin⟩

/-- A candidate passes the full-graph path check exactly when it is a path in the input graph. -/
theorem checkedGraphPath_meets {w : ℕ} {p : Program} {f vt et : ℕ}
    (hp : p.procs[f]? = some (checkedGraphPath vt et))
    (hV : Meets w p vt (checkedVerticesSpec w))
    (hE : Meets w p et (checkedPathEdgesSpec w)) :
    Meets w p f (checkedGraphPathSpec w) := by
  sep_enter ⟨G, P⟩ with ha hb hc hlen
  sep_step from (P.verts, G.n) with hv hvSpec
  sep_step
  · sep_run
    rw [isPathIn_full_iff hlen]
    exact ⟨fun hEq => by wr_omega, fun hgood => by have := hvSpec.mpr hgood.1; wr_omega⟩
  · sep_step
    sep_step from (G, P) with he heSpec
    sep_run
    rw [isPathIn_full_iff hlen, heSpec]
    exact ⟨fun h => ⟨hvSpec.mp (by wr_omega), h⟩, And.right⟩

/-- Check that no internal vertex of a path belongs to the given society vertex array. -/
wram_def checkedPathInterior (findWord : ℕ) (a, n, b, k) {
  count := n - 2
  for i in 0 .. count {
    x := mem[a + (i + 1)]
    atSite := findWord(b, k, x)
    if atSite < k { return 0 }
  }
  return 1
}

/-- Specification of the properness check for the transaction definition in Section 4. -/
def checkedPathInteriorSpec (w : ℕ) : Spec (Path × List ℕ) where
  pre := fun (P, Ω) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, P.verts.length, b, Ω.length] ∧
      a + P.verts.length < 2 ^ w ∧ b + Ω.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list a P.verts * Assn.list b Ω *
    $ (((20 * Ω.length + 100) * P.verts.length + 60 : ℕ) : ℤ)
  post := fun (P, Ω) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, P.verts.length, b, Ω.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ v ∈ P.inner, v ∉ Ω)⌝ * Assn.list a P.verts * Assn.list b Ω

private theorem inner_length (P : Path) : P.inner.length = P.verts.length - 2 := by
  simp [Path.inner, List.length_dropLast, List.length_tail]
  wr_omega

private theorem inner_get (P : Path) (i : ℕ) (hi : i < P.inner.length) :
    P.inner[i] = P.verts[i + 1]'(by rw [inner_length] at hi; wr_omega) := by
  simp [Path.inner, List.getElem_dropLast, List.getElem_tail]

/-- The properness check excludes precisely the society vertices in the path interior. -/
theorem checkedPathInterior_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedPathInterior findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedPathInteriorSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨P, Ω⟩ with ha hb hw
  sep_step
  have hcount : count = P.inner.length := hcount.trans (inner_length P).symm
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, P.verts.length, b, Ω.length, count, i, r.1, r.2],
      i ≤ P.inner.length ∧ (∀ t < i, P.inner.getD t 0 ∉ Ω),
      (20 * Ω.length + 80) * (P.inner.length - i) + 5,
      [Assn.list a P.verts, Assn.list b Ω]⟩) with ⟨oldX, oldSite⟩
  · have hi : i < P.inner.length := by wr_omega
    have hv : i + 1 < P.verts.length := by rw [inner_length] at hi; wr_omega
    have hg := (List.getD_eq_getElem P.inner 0 hi).trans (inner_get P i hi)
    sep_step
    sep_step from (Ω, P.verts[i + 1]) with _ hsite hbefore hat
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (P.inner.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 20 * Ω.length + 80 by positivity)
        push_cast
        wr_linarith only [hm]
      refine ⟨fun hEq => by wr_omega, fun hall => False.elim ?_⟩
      have hmem : Ω[atSite] ∈ Ω := List.getElem_mem hcond
      have he := (List.getD_eq_getElem Ω 0 hcond).symm.trans (hat hcond)
      rw [he, ← inner_get P i hi] at hmem
      exact hall _ (List.getElem_mem hi) hmem
    · sep_run
      intro t ht
      rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with ht' | rfl
      · exact hinv_1 t ht'
      · intro hx
        obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
        exact hbefore j (by wr_omega) ((List.getD_eq_getElem Ω 0 hj).trans (he.trans hg))
  · sep_run
    · simp [hcount]
    refine ⟨fun _ v hv => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    simpa only [List.getD_eq_getElem _ _ hi] using hinv_1 i (by wr_omega)
  all_goals
    have hn : P.inner.length ≤ P.verts.length := by rw [inner_length]; wr_omega
    have hp := Nat.mul_le_mul_left (20 * Ω.length + 80) hn
    have hpi : ((20 * Ω.length + 80) * P.inner.length : ℕ) ≤
        (20 * Ω.length + 80) * P.verts.length := hp
    have hm : (20 * (Ω.length : ℤ) + 80) * P.inner.length ≤
        (20 * (Ω.length : ℤ) + 80) * P.verts.length := by exact_mod_cast hpi
    have hni : (P.inner.length : ℤ) ≤ P.verts.length := by exact_mod_cast hn
    simp only [hcount, Nat.sub_zero]
    push_cast
    wr_nlinarith only [hm, hni, show (0 : ℤ) ≤ P.verts.length by positivity]

end MinorDecomp
