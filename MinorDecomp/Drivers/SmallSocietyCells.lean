module

public import MinorDecomp.Drivers.SmallSocietyChecker
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the cells of a rendition

Each cell has three length-prefixed lists and a face flag. The reader
bounds each field by the remaining candidate words.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Parse the layout of one cell and return the offset after its face flag. -/
wram_def checkedCellEnd (listEnd : ℕ) (a, n, i) {
  afterPorts := listEnd(a, n, i)
  if afterPorts == 0 { return 0 }
  afterVerts := listEnd(a, n, afterPorts)
  if afterVerts == 0 { return 0 }
  afterEdges := listEnd(a, n, afterVerts)
  if afterEdges == 0 { return 0 }
  if afterEdges < n { return afterEdges + 1 } else { return 0 }
}

/-- The word offset after a complete cell encoding, or zero on truncation. -/
def checkedCellEndOffset (xs : List ℕ) (i : ℕ) : ℕ :=
  let p := checkedListEndOffset xs i
  let v := checkedListEndOffset xs p
  let e := checkedListEndOffset xs v
  if p ≠ 0 ∧ v ≠ 0 ∧ e ≠ 0 ∧ e < xs.length then e + 1 else 0

/-- The cell layout scan preserves the candidate buffer. -/
def checkedCellEndSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, i) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ a + xs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs * $ 220
  post := fun (xs, i) args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ r = checkedCellEndOffset xs i⌝ * Assn.list a xs

/-- The three list reads and final flag check implement the cell cursor. -/
theorem checkedCellEnd_meets {w : ℕ} {p : Program} {f listEnd : ℕ}
    (hp : p.procs[f]? = some (checkedCellEnd listEnd))
    (hEnd : Meets w p listEnd (checkedListEndSpec w)) :
    Meets w p f (checkedCellEndSpec w) := by
  sep_enter ⟨xs, i⟩
  sep_step from (xs, i) with hp'
  change afterPorts = checkedListEndOffset xs i at hp'
  sep_step
  · sep_run
    simp [checkedCellEndOffset, ← hp', hcond]
  · sep_step
    sep_step from (xs, afterPorts) with hv'
    change afterVerts = checkedListEndOffset xs afterPorts at hv'
    sep_step
    · sep_run
      simp [checkedCellEndOffset, ← hp', ← hv', hcond, hcond_1]
    · sep_step
      sep_step from (xs, afterVerts) with he'
      change afterEdges = checkedListEndOffset xs afterVerts at he'
      sep_run
      all_goals simp [checkedCellEndOffset, ← hp', ← hv', ← he', hcond, hcond_1, hcond_2]
      all_goals assumption

private theorem encoded_list_drop {xs l rest : List ℕ} {i : ℕ}
    (h : xs.drop i = encList l ++ rest) :
    xs.drop (i + 1 + l.length) = rest := by
  have he : i + 1 + l.length = i + (encList l).length := by
    simp only [encList, List.length_cons]
    wr_omega
  rw [he, ← List.drop_drop, h]
  simp

/-- A successful cell read consumes precisely a cell prefix of the rendition encoding. -/
theorem checkedCellEndOffset_eq_iff {xs : List ℕ} {i e : ℕ} (he : e ≠ 0) :
    checkedCellEndOffset xs i = e ↔
      ∃ c : Cell, ∃ suffix : List ℕ, xs.drop i = c.encode ++ suffix ∧
        e = i + c.encode.length := by
  wr_set p := checkedListEndOffset xs i
  wr_set v := checkedListEndOffset xs p
  wr_set z := checkedListEndOffset xs v
  change (if p ≠ 0 ∧ v ≠ 0 ∧ z ≠ 0 ∧ z < xs.length then z + 1 else 0) = e ↔ _
  constructor
  · intro h
    split at h
    · rename_i hbound
      obtain ⟨ports, rp, hp, ep⟩ := (checkedListEndOffset_eq_iff hbound.1).mp rfl
      obtain ⟨verts, rv, hv, ev⟩ := (checkedListEndOffset_eq_iff hbound.2.1).mp rfl
      obtain ⟨edges, re, hz, ez⟩ := (checkedListEndOffset_eq_iff hbound.2.2.1).mp rfl
      have hrp := encoded_list_drop hp
      have hrv := encoded_list_drop hv
      have hre := encoded_list_drop hz
      rw [← ep, hv] at hrp
      rw [← ev, hz] at hrv
      rw [← ez, List.drop_eq_getElem_cons hbound.2.2.2] at hre
      refine ⟨⟨ports, verts, edges, xs[z]'hbound.2.2.2⟩, xs.drop (z + 1), ?_, ?_⟩
      · rw [hp, ← hrp, ← hrv, ← hre]
        simp [Cell.encode, List.append_assoc]
      · simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
        wr_omega
    · exact False.elim (he h.symm)
  · rintro ⟨c, suffix, hc, hend⟩
    have hp : xs.drop i = encList c.ports ++
        (encList c.verts ++ (encList c.edges ++ (c.face :: suffix))) := by
      simpa [Cell.encode, List.append_assoc] using hc
    have ep : p = i + 1 + c.ports.length :=
      (checkedListEndOffset_eq_iff (by wr_omega)).mpr ⟨_, _, hp, rfl⟩
    have hv : xs.drop p = encList c.verts ++ (encList c.edges ++ (c.face :: suffix)) := by
      rw [ep]
      exact encoded_list_drop hp
    have ev : v = p + 1 + c.verts.length :=
      (checkedListEndOffset_eq_iff (by wr_omega)).mpr ⟨_, _, hv, rfl⟩
    have hz : xs.drop v = encList c.edges ++ (c.face :: suffix) := by
      rw [ev]
      exact encoded_list_drop hv
    have ez : z = v + 1 + c.edges.length :=
      (checkedListEndOffset_eq_iff (by wr_omega)).mpr ⟨_, _, hz, rfl⟩
    have hzTail : xs.drop z = c.face :: suffix := by
      rw [ez]
      exact encoded_list_drop hz
    have hlen := congrArg List.length hzTail
    simp only [List.length_drop, List.length_cons] at hlen
    have hbound : p ≠ 0 ∧ v ≠ 0 ∧ z ≠ 0 ∧ z < xs.length :=
      ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
    split
    · simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil] at hend
      wr_omega
    · contradiction

/-- Check that a listed edge exists and both its endpoints occur in the cell's vertex list. -/
wram_def checkedCellEdge (findWord : ℕ) (a, m, b, n, j) {
  if j < m { skip } else { return 0 }
  u := mem[a + (j + j)]
  v := mem[a + (j + j + 1)]
  atU := findWord(b, n, u)
  atV := findWord(b, n, v)
  if atU < n {
    if atV < n { return 1 }
  }
  return 0
}

/-- The local edge condition in `Rendition.IsRendition` (Section 4). -/
def CellContainsEdge (G : Graph) (verts : List ℕ) (j : ℕ) : Prop :=
  ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∈ verts ∧ (G.edge ⟨j, h⟩).2 ∈ verts

/-- The test reads the graph edge array and the cell vertex list. -/
def checkedCellEdgeSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, verts, j) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, G.m, b, verts.length, j] ∧ a + G.m + G.m < 2 ^ w ∧
      b + verts.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b verts *
    $ ((40 * verts.length + 150 : ℕ) : ℤ)
  post := fun (G, verts, j) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, G.m, b, verts.length, j] ∧ r ≤ 1 ∧
      (r = 1 ↔ CellContainsEdge G verts j)⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b verts

theorem findResult_lt_iff_mem (xs : List ℕ) (v r : ℕ)
    (hb : ∀ i < r, xs.getD i 0 ≠ v)
    (hh : r < xs.length → xs.getD r 0 = v) :
    r < xs.length ↔ v ∈ xs := by
  constructor
  · intro h
    have hm : xs[r] ∈ xs := List.getElem_mem h
    rwa [← List.getD_eq_getElem _ _ h, hh h] at hm
  · intro hm
    obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hm
    by_contra! h
    exact hb i (by wr_omega) ((List.getD_eq_getElem _ _ hi).trans hval)

/-- Checking the actual two input endpoints works for loops and parallel edges as well. -/
theorem checkedCellEdge_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedCellEdge findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedCellEdgeSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨G, verts, j⟩ with ha hb hw
  sep_step
  · sep_step
    have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hU : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edge ⟨j, hcond⟩).1 := by
      rw [edgeCells_getElem_fst hcond, List.getD_eq_getElem _ _ hcond]
      rfl
    have hV : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edge ⟨j, hcond⟩).2 := by
      rw [edgeCells_getElem_snd hcond, List.getD_eq_getElem _ _ hcond]
      rfl
    sep_step
    rw [hU] at hu
    subst hu
    sep_step
    rw [hV] at hv
    subst hv
    sep_step from (verts, (G.edge ⟨j, hcond⟩).1) with huLe huBefore huHit
    sep_step from (verts, (G.edge ⟨j, hcond⟩).2) with hvLe hvBefore hvHit
    have hu := findResult_lt_iff_mem _ _ _ huBefore huHit
    have hv := findResult_lt_iff_mem _ _ _ hvBefore hvHit
    have he : CellContainsEdge G verts j ↔
        atU < verts.length ∧ atV < verts.length := by
      rw [hu, hv]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hcond, h⟩⟩
    sep_run
    all_goals rw [he]
    all_goals wr_omega
  · sep_run
    simp [CellContainsEdge, Nat.not_lt.mpr hcond]

/-- Check all edge identifiers in a cell. -/
wram_def checkedCellEdges (edgeTest : ℕ) (a, m, b, n, c, k) {
  for i in 0 .. k {
    j := mem[c + i]
    ok := edgeTest(a, m, b, n, j)
    if ok == 0 { return 0 }
  }
  return 1
}

/-- The scan keeps the graph and the contents of the cell read-only. -/
def checkedCellEdgesSpec (w : ℕ) : Spec (Graph × Cell) where
  pre := fun (G, C) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, G.m, b, C.verts.length, c, C.edges.length] ∧
      a + G.m + G.m < 2 ^ w ∧ b + C.verts.length < 2 ^ w ∧ c + C.edges.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b C.verts * Assn.list c C.edges *
    $ (((40 * C.verts.length + 250) * C.edges.length + 40 : ℕ) : ℤ)
  post := fun (G, C) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, G.m, b, C.verts.length, c, C.edges.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ j ∈ C.edges, CellContainsEdge G C.verts j)⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b C.verts * Assn.list c C.edges

/-- The scan enforces the local edge clause of a rendition. -/
theorem checkedCellEdges_meets {w : ℕ} {p : Program} {f edgeTest : ℕ}
    (hp : p.procs[f]? = some (checkedCellEdges edgeTest))
    (hEdge : Meets w p edgeTest (checkedCellEdgeSpec w)) :
    Meets w p f (checkedCellEdgesSpec w) := by
  sep_enter ⟨G, C⟩
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, G.m, b, C.verts.length, c, C.edges.length, i, r.1, r.2],
      i ≤ C.edges.length ∧ (∀ t < i, CellContainsEdge G C.verts (C.edges.getD t 0)),
      (40 * C.verts.length + 230) * (C.edges.length - i) + 5,
      [Assn.list a (edgeCells G.edges), Assn.list b C.verts, Assn.list c C.edges]⟩)
    with ⟨oldJ, oldOk⟩
  · sep_step
    sep_step from (G, C.verts, C.edges[i]) with _ hbit hcorrect
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (C.edges.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 40 * C.verts.length + 230 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by
        have := hcorrect.mpr (hall _ (List.getElem_mem hhi))
        wr_omega⟩
    · sep_run
      intro t ht
      rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 t hlt
      · rw [List.getD_eq_getElem _ _ hhi]
        exact hcorrect.mp (by wr_omega)
  · sep_run
    refine ⟨fun _ j hj => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    simpa only [List.getD_eq_getElem _ _ hi] using hinv_1 i (by wr_omega)

/-- Test that each entry of the first array occurs in the second array. -/
wram_def checkedListSubset (findWord : ℕ) (a, n, b, m) {
  for i in 0 .. n {
    x := mem[a + i]
    found := findWord(b, m, x)
    if found == m { return 0 }
  }
  return 1
}

/-- Membership of every terminal among the vertices can be checked without scratch. -/
def checkedListSubsetSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, xs.length, b, ys.length] ∧ a + xs.length < 2 ^ w ∧
      b + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs * Assn.list b ys * $ (((20 * ys.length + 100) * xs.length + 40 : ℕ) : ℤ)
  post := fun (xs, ys) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, xs.length, b, ys.length] ∧ r ≤ 1 ∧ (r = 1 ↔ ∀ x ∈ xs, x ∈ ys)⌝ *
    Assn.list a xs * Assn.list b ys

/-- Standard search on the second array gives the exact list inclusion test. -/
theorem checkedListSubset_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedListSubset findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedListSubsetSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨xs, ys⟩
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, xs.length, b, ys.length, i, r.1, r.2],
      i ≤ xs.length ∧ (∀ t < i, xs.getD t 0 ∈ ys),
      (20 * ys.length + 80) * (xs.length - i) + 5,
      [Assn.list a xs, Assn.list b ys]⟩) with ⟨oldX, oldFound⟩
  · sep_step
    sep_step from (ys, xs[i]) with hle hbefore hat
    have hmem := findResult_lt_iff_mem _ _ _ hbefore hat
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (xs.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 20 * ys.length + 80 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by
        have := hmem.mpr (hall _ (List.getElem_mem hhi))
        wr_omega⟩
    · sep_run
      intro t ht
      rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 t hlt
      · rw [List.getD_eq_getElem _ _ hhi]
        exact hmem.mp (by wr_omega)
  · sep_run
    refine ⟨fun _ x hx => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [List.getD_eq_getElem _ _ hi] using hinv_1 i (by wr_omega)

/-- Reject a cell vertex number outside the graph. Repeated entries are allowed. -/
wram_def checkedAllBelow (a, n, cap) {
  for i in 0 .. n {
    if mem[a + i] < cap { skip } else { return 0 }
  }
  return 1
}

/-- The scan tests the vertex range clause of `Rendition.IsRendition`. -/
def checkedAllBelowSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, cap) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, cap] ∧ a + xs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs * $ ((35 * xs.length + 25 : ℕ) : ℤ)
  post := fun (xs, cap) args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length, cap] ∧ r ≤ 1 ∧ (r = 1 ↔ ∀ x ∈ xs, x < cap)⌝ * Assn.list a xs

/-- Checking the list entries enforces just the range condition. -/
theorem checkedAllBelow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedAllBelow) :
    Meets w p f (checkedAllBelowSpec w) := by
  sep_enter ⟨xs, cap⟩
  sep_for (fun i =>
    ⟨[a, xs.length, cap, i], i ≤ xs.length ∧ (∀ t < i, xs.getD t 0 < cap),
      20 * (xs.length - i) + 5, [Assn.list a xs]⟩)
  · sep_run
    · intro t ht
      rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 t hlt
      · rwa [List.getD_eq_getElem _ _ hhi]
    · exact ⟨fun he => by wr_omega, fun hall => False.elim
        ((Nat.not_lt.mpr hcond) (hall _ (List.getElem_mem hhi)))⟩
  · sep_run
    refine ⟨fun _ x hx => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [List.getD_eq_getElem _ _ hi] using hinv_1 i (by wr_omega)

end MinorDecomp
