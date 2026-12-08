module

public import MinorDecomp.Drivers.SmallSocietyChecker
import WordRAM.Sep.Tactic
import Mathlib.Data.List.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Layout of a transaction's path list

Read the paths one at a time from a tagged answer. The offset advances
through each valid path and stays zero once a field fails.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- The cursor after scanning `k` encoded records. The cursor zero signals failure. -/
def checkedChunksEndOffset (next : List ℕ → ℕ → ℕ) (xs : List ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | k + 1 =>
    let cursor := checkedChunksEndOffset next xs start k
    if cursor = 0 then 0 else next xs cursor

/-- Read `k` record layouts starting at offset `start`, stopping at a malformed record. -/
wram_def checkedChunksEnd (chunkEnd : ℕ) (a, n, start, k) {
  cursor := start
  for i in 0 .. k {
    if cursor == 0 { return 0 }
    cursor := chunkEnd(a, n, cursor)
  }
  return cursor
}

/-- The record-list reader preserves the buffer and returns the cumulative end offset. -/
def checkedChunksEndSpec (w cost : ℕ) (next : List ℕ → ℕ → ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, start, k) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, start, k] ∧ a + xs.length < 2 ^ w⌝ *
    Assn.list a xs * $ (((cost + 60) * k + 30 : ℕ) : ℤ)
  post := fun (xs, start, k) args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length, start, k] ∧ r = checkedChunksEndOffset next xs start k⌝ *
    Assn.list a xs

theorem checkedChunksEndOffset_eq_zero_of_le {next : List ℕ → ℕ → ℕ} {xs : List ℕ} {start i k : ℕ}
    (hik : i ≤ k) (hz : checkedChunksEndOffset next xs start i = 0) :
    checkedChunksEndOffset next xs start k = 0 := by
  induction k, hik using Nat.le_induction with
  | base => exact hz
  | succ k _ ih => simp [checkedChunksEndOffset, ih]

/-- The contract of a cursor that reads one record without modifying the candidate. -/
def checkedChunkEndSpec (w cost : ℕ) (need : Prop) (next : List ℕ → ℕ → ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, i) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ a + xs.length < 2 ^ w ∧ need⌝ *
    Assn.list a xs * $ (cost : ℤ)
  post := fun (xs, i) args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ r = next xs i⌝ * Assn.list a xs

/-- The verified reader consumes the record layouts in order. -/
theorem checkedChunksEnd_meets {w cost : ℕ} {p : Program} {f chunkEnd : ℕ}
    {next : List ℕ → ℕ → ℕ} {need : Prop}
    (hw : 1 < 2 ^ w) (hneed : need) (hp : p.procs[f]? = some (checkedChunksEnd chunkEnd))
    (hChunk : Meets w p chunkEnd (checkedChunkEndSpec w cost need next)) :
    Meets w p f (checkedChunksEndSpec w cost next) := by
  sep_enter ⟨xs, start, k⟩
  sep_step
  sep_for (fun i (cursor : ℕ) =>
    ⟨[a, xs.length, start, k, cursor, i],
      i ≤ k ∧ cursor = checkedChunksEndOffset next xs start i,
      (cost + 40) * (k - i) + 5, [Assn.list a xs]⟩) with cursor
  · sep_step
    · sep_run
      -- remaining loop credits cover the early return
      · have hmul : (0 : ℤ) ≤ ((cost : ℤ) + 40) * ((k : ℤ) - i - 1) :=
          Int.mul_nonneg (by wr_omega) (by wr_omega)
        have hstep : ((cost : ℤ) + 40) * ((k : ℤ) - i - 1) =
            ((cost : ℤ) + 40) * ((k : ℤ) - i) - ((cost : ℤ) + 40) := by
          rw [Int.mul_sub, Int.mul_one]
        wr_omega
      · exact (checkedChunksEndOffset_eq_zero_of_le (Nat.le_of_lt hhi) (hinv_1.symm.trans hcond)).symm
    · sep_step
      sep_step from (xs, cursor) with hend
      simp only [checkedChunksEndOffset, ← hinv_1, hcond, ↓reduceIte]
      assumption
  · sep_run

/-- The cursor after scanning `k` path records. -/
def checkedPathsEndOffset := checkedChunksEndOffset checkedPathEndOffset

/-- The path-list reader uses the common record loop. -/
def checkedPathsEnd := checkedChunksEnd

/-- The cumulative offset after reading the path list. -/
def checkedPathsEndSpec (w : ℕ) := checkedChunksEndSpec w 200 checkedPathEndOffset

/-- A path cursor implements one step of the common record loop. -/
theorem checkedPathsEnd_meets {w : ℕ} {p : Program} {f pathEnd : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some (checkedPathsEnd pathEnd))
    (hPath : Meets w p pathEnd (checkedPathEndSpec w)) :
    Meets w p f (checkedPathsEndSpec w) := by
  apply checkedChunksEnd_meets (need := True) hw trivial hp
  simpa only [checkedChunkEndSpec, checkedPathEndSpec, and_true, Nat.cast_ofNat] using hPath

/-- A nonzero cursor identifies a path list of the declared order and gives its
exact end offset. -/
theorem checkedPathsEndOffset_eq_iff {xs : List ℕ} {start k e : ℕ}
    (hs : start ≠ 0) (he : e ≠ 0) :
    checkedPathsEndOffset xs start k = e ↔
      ∃ (ps : List Path) (suffix : List ℕ),
        ps.length = k ∧ xs.drop start = ps.flatMap Path.encode ++ suffix ∧
        (∀ P ∈ ps, P.edges.length + 1 = P.verts.length) ∧
        e = start + (ps.flatMap Path.encode).length := by
  induction k generalizing e with
  | zero =>
    constructor
    · intro h
      exact ⟨[], xs.drop start, rfl, rfl, by simp, h.symm⟩
    · rintro ⟨ps, _, hps, _, _, hend⟩
      have hz : ps = [] := List.length_eq_zero_iff.mp hps
      simpa [checkedPathsEndOffset, checkedChunksEndOffset, hz] using hend.symm
  | succ k ih =>
    wr_set cursor := checkedPathsEndOffset xs start k
    change (if cursor = 0 then 0 else checkedPathEndOffset xs cursor) = e ↔ _
    constructor
    · intro h
      split at h
      · exact False.elim (he h.symm)
      · rename_i hcur
        obtain ⟨ps, rest, hlen, hprefix, hshape, hin⟩ := (ih hcur).mp rfl
        obtain ⟨P, suffix, hpath, hP, hend⟩ := (checkedPathEndOffset_eq_iff he).mp h
        have hrest : xs.drop cursor = rest := by
          rw [hin, ← List.drop_drop, hprefix]
          simp
        have hr : rest = P.encode ++ suffix := hrest.symm.trans hpath
        refine ⟨ps ++ [P], suffix, by simp [hlen], ?_, ?_, ?_⟩
        · simp [hprefix, hr, List.append_assoc]
        · intro Q hQ
          rcases List.mem_append.mp hQ with hQ | hQ
          · exact hshape Q hQ
          · simpa using (List.mem_singleton.mp hQ) ▸ hP
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append]
          wr_omega
    · rintro ⟨ps, suffix, hlen, hprefix, hshape, hend⟩
      rcases List.eq_nil_or_concat' ps with hnil | ⟨pre, P, rfl⟩
      · simp [hnil] at hlen
      · have hpLen : pre.length = k := by simpa using hlen
        have hp : xs.drop start = pre.flatMap Path.encode ++ (P.encode ++ suffix) := by
          simpa [List.append_assoc] using hprefix
        have hpShape : ∀ Q ∈ pre, Q.edges.length + 1 = Q.verts.length :=
          fun Q hQ => hshape Q (List.mem_append_left _ hQ)
        have hcur : cursor = start + (pre.flatMap Path.encode).length :=
          (ih (by wr_omega)).mpr ⟨pre, P.encode ++ suffix, hpLen, hp, hpShape, rfl⟩
        have hr : xs.drop cursor = P.encode ++ suffix := by
          rw [hcur, ← List.drop_drop, hp]
          simp
        have hP := hshape P (by simp)
        have hout : e = cursor + P.encode.length := by
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append] at hend
          wr_omega
        have hn : cursor ≠ 0 := by wr_omega
        simp only [hn, ↓reduceIte]
        exact (checkedPathEndOffset_eq_iff he).mpr ⟨P, suffix, hr, hP, hout⟩

/-- Check the tag and declared order of a transaction, and read exactly that many paths. -/
wram_def checkedTransactionLayout (pathsEnd : ℕ) (a, n, q) {
  if n < 2 { return 0 }
  if mem[a] == 0 { skip } else { return 0 }
  if mem[a + 1] == q { skip } else { return 0 }
  endPos := pathsEnd(a, n, 2, q)
  if endPos == n { return 1 } else { return 0 }
}

/-- The layout test accepts exactly encodings of a path list of the given order, with
a correct vertex count in each path. -/
def checkedTransactionLayoutSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (out, q) args => ⨆ a : ℕ,
    ⌜args = [a, out.length, q] ∧ a + out.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list a out * $ ((260 * q + 110 : ℕ) : ℤ)
  post := fun (out, q) args r => ⨆ a : ℕ,
    ⌜args = [a, out.length, q] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ T : Transaction, T.paths.length = q ∧
        (∀ P ∈ T.paths, P.edges.length + 1 = P.verts.length) ∧ out = 0 :: T.encode)⌝ *
    Assn.list a out

private theorem transaction_layout_parts {out : List ℕ} {q : ℕ} :
    (∃ T : Transaction, T.paths.length = q ∧
      (∀ P ∈ T.paths, P.edges.length + 1 = P.verts.length) ∧ out = 0 :: T.encode) ↔
    2 ≤ out.length ∧ out.getD 0 0 = 0 ∧ out.getD 1 0 = q ∧
      checkedPathsEndOffset out 2 q = out.length := by
  constructor
  · rintro ⟨T, hlen, hshape, rfl⟩
    have htotal : (0 :: T.encode).length = 2 + (T.paths.flatMap Path.encode).length := by
      simp only [Transaction.encode, List.length_cons]
      wr_omega
    refine ⟨by wr_omega, rfl, hlen, ?_⟩
    apply (checkedPathsEndOffset_eq_iff (by decide) (by wr_omega)).mpr
    exact ⟨T.paths, [], hlen, by simp [Transaction.encode], hshape, htotal⟩
  · rintro ⟨hlen, ht, hq, hr⟩
    obtain ⟨ps, suffix, hps, hp, hshape, he⟩ :=
      (checkedPathsEndOffset_eq_iff (by decide) (by wr_omega)).mp hr
    have hlen' := congrArg List.length hp
    simp only [List.length_drop, List.length_append] at hlen'
    have hnil : suffix = [] := List.length_eq_zero_iff.mp (by wr_omega)
    refine ⟨⟨ps⟩, hps, hshape, ?_⟩
    rw [hnil, List.append_nil] at hp
    have h0 : 0 < out.length := by wr_omega
    have h1 : 1 < out.length := by wr_omega
    have hh : out = out[0] :: out[1] :: out.drop 2 := by
      have h0' := List.drop_eq_getElem_cons h0
      have h1' := List.drop_eq_getElem_cons h1
      simpa only [List.drop_zero, h1'] using h0'
    rw [List.getD_eq_getElem _ _ h0] at ht
    rw [List.getD_eq_getElem _ _ h1] at hq
    rw [ht, hq, hp] at hh
    simpa only [Transaction.encode, hps] using hh

/-- The Word-RAM transaction layout test checks the whole encoded buffer. -/
theorem checkedTransactionLayout_meets {w : ℕ} {p : Program} {f pathsEnd : ℕ}
    (hp : p.procs[f]? = some (checkedTransactionLayout pathsEnd))
    (hPaths : Meets w p pathsEnd (checkedPathsEndSpec w)) :
    Meets w p f (checkedTransactionLayoutSpec w) := by
  sep_enter ⟨out, q⟩
  sep_step
  · sep_run
    simp [transaction_layout_parts, Nat.not_le.mpr hcond]
  · sep_step
    have h0 : 0 < out.length := by wr_omega
    have h1 : 1 < out.length := by wr_omega
    sep_step
    · sep_step
      sep_step
      · sep_step
        sep_step from (out, 2, q)
        sep_run
        all_goals simp_all only [transaction_layout_parts, checkedPathsEndOffset, List.getD_eq_getElem _ _ h0,
          List.getD_eq_getElem _ _ h1, true_and, Nat.zero_ne_one, iff_self]
      · sep_run
        simp only [transaction_layout_parts, List.getD_eq_getElem _ _ h1, hcond_2, and_false, false_and, Nat.zero_ne_one]
    · sep_run
      simp only [transaction_layout_parts, List.getD_eq_getElem _ _ h0, hcond_1, and_false, false_and, Nat.zero_ne_one]

/-- Check one encoded path against the graph and the society vertex list after its layout check. -/
wram_def checkedEncodedPath (graphPath interior : ℕ) (a, m, b, c, k, cap) {
  n := mem[b]
  vertices := b + 1
  edgeHeader := vertices + n
  count := mem[edgeHeader]
  edges := edgeHeader + 1
  ok := graphPath(a, m, vertices, n, edges, count, cap)
  if ok == 0 { return 0 }
  proper := interior(vertices, n, c, k)
  return proper
}

/-- A decoded layout lets the checker test the path and keep the encoded input in place. -/
def checkedEncodedPathSpec (w : ℕ) : Spec (Society × Path) where
  pre := fun (S, P) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, S.graph.m, b, c, S.sites.length, S.graph.n] ∧
      a + S.graph.m + S.graph.m < 2 ^ w ∧ b + P.encode.length < 2 ^ w ∧
      c + S.sites.length < 2 ^ w ∧ P.edges.length + 1 = P.verts.length ∧ 2 < 2 ^ w⌝ *
    Assn.list a (edgeCells S.graph.edges) * Assn.list b P.encode * Assn.list c S.sites *
    $ ((((20 * P.verts.length + 100) * P.verts.length + 150 * P.edges.length) +
          (20 * S.sites.length + 100) * P.verts.length + 220 : ℕ) : ℤ)
  post := fun (S, P) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, S.graph.m, b, c, S.sites.length, S.graph.n] ∧ r ≤ 1 ∧
      (r = 1 ↔ P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
        ∀ v ∈ P.inner, v ∉ S.sites)⌝ *
    Assn.list a (edgeCells S.graph.edges) * Assn.list b P.encode * Assn.list c S.sites

private theorem list_pathEncode (b : ℕ) (P : Path) :
    Assn.list b P.encode =
      (b ↦ P.verts.length) * Assn.list (b + 1) P.verts *
        ((b + 1 + P.verts.length) ↦ P.edges.length) *
          Assn.list (b + 1 + P.verts.length + 1) P.edges := by
  simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons]
  rw [show b + (P.verts.length + 1) = b + 1 + P.verts.length by wr_omega]
  ac_rfl

/-- The encoded path checker meets the path and properness conditions of a transaction. -/
theorem checkedEncodedPath_meets {w : ℕ} {p : Program} {f gp ip : ℕ}
    (hp : p.procs[f]? = some (checkedEncodedPath gp ip))
    (hGraph : Meets w p gp (checkedGraphPathSpec w))
    (hInner : Meets w p ip (checkedPathInteriorSpec w)) :
    Meets w p f (checkedEncodedPathSpec w) := by
  sep_enter ⟨S, P⟩ with ha hb hc hlen hw
  have henc : P.encode.length = P.verts.length + P.edges.length + 2 := by
    simp only [Path.encode, encList, List.length_append, List.length_cons]
    wr_omega
  sep_apply list_pathEncode b P
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (S.graph, P) with _ _ hg hgood
  sep_step
  · sep_apply (list_pathEncode b P).symm
    sep_run
    exact ⟨fun hEq => by wr_omega, fun h => by have := hgood.mpr h.1; wr_omega⟩
  · sep_step
    sep_step from (P, S.sites) with _ hi hin
    sep_apply (list_pathEncode b P).symm
    sep_run
    rw [hin]
    exact ⟨fun h => ⟨hgood.mp (by wr_omega), h⟩, And.right⟩

/-- Test whether position `k` is strictly between `i` and `j` in forward cyclic order. -/
wram_def checkedCyclicBetween (i, j, k) {
  if i < j {
    if i < k {
      if k < j { return 1 }
    }
  } else {
    if i < k { return 1 }
    if k < j { return 1 }
  }
  return 0
}

/-- Specification of the cyclic comparison in the crookedness test of Section 4. -/
def checkedCyclicBetweenSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (i, j, k) args => ⌜args = [i, j, k] ∧ 1 < 2 ^ w⌝ * $ 50
  post := fun (i, j, k) args r =>
    ⌜args = [i, j, k] ∧ r ≤ 1 ∧ (r = 1 ↔ CyclicBetween i j k)⌝

/-- The cyclic comparison accounts for the wrap at the end of the society vertex list. -/
theorem checkedCyclicBetween_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedCyclicBetween) :
    Meets w p f (checkedCyclicBetweenSpec w) := by
  sep_enter ⟨i, j, k⟩
  sep_run
  all_goals unfold CyclicBetween
  all_goals split <;> wr_omega

/-- Scan the positions of all ends for one strictly inside the given directed arc. -/
wram_def checkedArcHasEnd (between : ℕ) (a, n, i, j) {
  for t in 0 .. n {
    k := mem[a + t]
    hit := between(i, j, k)
    if hit == 1 { return 1 }
  }
  return 0
}

/-- Specification of the end scan on a list of positions in the society. -/
def checkedArcHasEndSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (ends, i, j) args => ⨆ a : ℕ,
    ⌜args = [a, ends.length, i, j] ∧ a + ends.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a ends * $ ((110 * ends.length + 25 : ℕ) : ℤ)
  post := fun (ends, i, j) args r => ⨆ a : ℕ,
    ⌜args = [a, ends.length, i, j] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ k ∈ ends, CyclicBetween i j k)⌝ * Assn.list a ends

/-- The scan detects exactly the ends that witness nonconsecutiveness in one direction. -/
theorem checkedArcHasEnd_meets {w : ℕ} {p : Program} {f between : ℕ}
    (hp : p.procs[f]? = some (checkedArcHasEnd between))
    (hBetween : Meets w p between (checkedCyclicBetweenSpec w)) :
    Meets w p f (checkedArcHasEndSpec w) := by
  sep_enter ⟨ends, i, j⟩
  sep_for (fun t (r : ℕ × ℕ) =>
    ⟨[a, ends.length, i, j, t, r.1, r.2],
      t ≤ ends.length ∧ (∀ s < t, ¬ CyclicBetween i j (ends.getD s 0)),
      90 * (ends.length - t) + 5, [Assn.list a ends]⟩) with ⟨oldK, oldHit⟩
  · sep_step
    sep_step from (i, j, ends[t]) with hhit hbetween
    sep_step
    · sep_run
      exact ⟨fun _ => ⟨ends[t], List.getElem_mem hhi, hbetween.mp hcond⟩, fun _ => rfl⟩
    · sep_run
      intro s hs hsBetween
      rcases Nat.lt_or_eq_of_le (show s ≤ t by wr_omega) with hlt | rfl
      · exact hinv_1 s hlt hsBetween
      · exact hcond (hbetween.mpr (by rwa [List.getD_eq_getElem _ _ hhi] at hsBetween))
  · sep_run
    refine ⟨fun hEq => by wr_omega, fun ⟨k, hk, hb⟩ => False.elim ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hk
    exact hinv_1 t (by wr_omega) (by rwa [List.getD_eq_getElem _ _ ht])

/-- Test for a transaction end in each of the two open arcs between the given positions. -/
wram_def checkedEndsSeparated (arc : ℕ) (a, n, i, j) {
  first := arc(a, n, i, j)
  if first == 0 { return 0 }
  second := arc(a, n, j, i)
  return second
}

/-- The two directed scans use the endpoint positions in the society order. -/
def checkedEndsSeparatedSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (Ω, ends, u, v) args => ⨆ a : ℕ,
    ⌜args = [a, ends.length, Ω.idxOf u, Ω.idxOf v] ∧
      a + ends.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (ends.map Ω.idxOf) * $ ((220 * ends.length + 100 : ℕ) : ℤ)
  post := fun (Ω, ends, u, v) args r => ⨆ a : ℕ,
    ⌜args = [a, ends.length, Ω.idxOf u, Ω.idxOf v] ∧ r ≤ 1 ∧
      (r = 1 ↔ ¬ ConsecutiveIn Ω ends u v)⌝ * Assn.list a (ends.map Ω.idxOf)

private theorem not_consecutive_iff_arc_ends (Ω ends : List ℕ) (u v : ℕ) :
    ¬ ConsecutiveIn Ω ends u v ↔
      (∃ k ∈ ends.map Ω.idxOf, CyclicBetween (Ω.idxOf u) (Ω.idxOf v) k) ∧
      (∃ k ∈ ends.map Ω.idxOf, CyclicBetween (Ω.idxOf v) (Ω.idxOf u) k) := by
  classical
  unfold ConsecutiveIn
  push Not
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩
    exact ⟨⟨_, ⟨a, ha, rfl⟩, hna⟩, ⟨_, ⟨b, hb, rfl⟩, hnb⟩⟩
  · rintro ⟨⟨_, ⟨a, ha, rfl⟩, hna⟩, ⟨_, ⟨b, hb, rfl⟩, hnb⟩⟩
    exact ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩

/-- The two arc scans decide the condition on each path in a crooked transaction. -/
theorem checkedEndsSeparated_meets {w : ℕ} {p : Program} {f arc : ℕ}
    (hp : p.procs[f]? = some (checkedEndsSeparated arc))
    (hArc : Meets w p arc (checkedArcHasEndSpec w)) :
    Meets w p f (checkedEndsSeparatedSpec w) := by
  sep_enter ⟨Ω, ends, u, v⟩
  sep_step from (ends.map Ω.idxOf, Ω.idxOf u, Ω.idxOf v) with _ hb hforward
  sep_step
  · sep_run
    rw [not_consecutive_iff_arc_ends]
    exact ⟨fun he => by wr_omega, fun h => by have := hforward.mpr h.1; wr_omega⟩
  · sep_step
    sep_step from (ends.map Ω.idxOf, Ω.idxOf v, Ω.idxOf u) with _ hbb hbackward
    sep_run
    rw [not_consecutive_iff_arc_ends, hbackward]
    exact ⟨fun h => ⟨hforward.mp (by wr_omega), h⟩, And.right⟩

end MinorDecomp
