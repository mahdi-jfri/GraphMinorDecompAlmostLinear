module

public import MinorDecomp.Drivers.SmallSocietyCells
import WordRAM.Sep.Tactic

/-!
# Finding node labels in a rendition map

A graph vertex is a node exactly when the label array contains its code.
The same test checks that the labeled vertices of a cell are all terminals.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Searching the nonzero label code tests the existential in `NodeMap.IsNode`. -/
theorem NodeMap.isNode_iff_mem_labelWords (M : NodeMap) (v : ℕ) :
    M.IsNode v ↔ v + 1 ∈ List.ofFn (fun i => labCode (M.lab i)) := by
  rw [NodeMap.IsNode, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi, labCode]⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases hl : M.lab i with
    | none => simp [hl, labCode] at hi
    | some u => simpa [hl, labCode] using hi

/-- Test whether a label is present on any flag. -/
wram_def checkedIsNode (findWord : ℕ) (a, n, v) {
  found := findWord(a, n, v + 1)
  if found < n { return 1 } else { return 0 }
}

/-- Search preserves the flag labels and returns the node-membership bit. -/
def checkedIsNodeSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, v) args => ⨆ a : ℕ,
    ⌜args = [a, M.F, v] ∧ a + M.F < 2 ^ w ∧ v + 1 < 2 ^ w⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i)) * $ ((20 * M.F + 100 : ℕ) : ℤ)
  post := fun (M, v) args r => ⨆ a : ℕ,
    ⌜args = [a, M.F, v] ∧ r ≤ 1 ∧ (r = 1 ↔ M.IsNode v)⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i))

/-- A single standard search suffices for the node test. -/
theorem checkedIsNode_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedIsNode findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedIsNodeSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨M, v⟩ with ha hv
  let ls := List.ofFn fun i => labCode (M.lab i)
  have hl : ls.length = M.F := List.length_ofFn
  sep_step from (ls, v + 1)
  have hBefore : ∀ i < found, ls.getD i 0 ≠ v + 1 := by assumption
  have hHit : found < ls.length → ls.getD found 0 = v + 1 := by assumption
  have hfound := findResult_lt_iff_mem ls (v + 1) found hBefore hHit
  have hNode : found < M.F ↔ M.IsNode v := by simpa only [hl, M.isNode_iff_mem_labelWords] using hfound
  sep_run
  all_goals rw [← hNode]
  all_goals wr_omega

/-- Check the node-terminal condition of `Rendition.IsRendition` (Section 4) on one cell. -/
wram_def checkedCellNodePorts (node findWord : ℕ) (a, F, vs, nv, ps, np) {
  for i in 0 .. nv {
    v := mem[vs + i]
    named := node(a, F, v)
    if named == 1 {
      pos := findWord(ps, np, v)
      if pos == np { return 0 }
    }
  }
  return 1
}

/-- The input contains the label, vertex and terminal lists. Each cell vertex must
already have passed the range check, so its label code fits. -/
def checkedCellNodePortsSpec (w : ℕ) : Spec (NodeMap × Cell) where
  pre := fun (M, C) args => ⨆ (a : ℕ) (vs : ℕ) (ps : ℕ),
    ⌜args = [a, M.F, vs, C.verts.length, ps, C.ports.length] ∧
      a + M.F < 2 ^ w ∧ vs + C.verts.length < 2 ^ w ∧ ps + C.ports.length < 2 ^ w ∧
      1 < 2 ^ w ∧ (∀ v ∈ C.verts, v + 1 < 2 ^ w)⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i)) * Assn.list vs C.verts * Assn.list ps C.ports *
    $ (((20 * M.F + 20 * C.ports.length + 200) * C.verts.length + 60 : ℕ) : ℤ)
  post := fun (M, C) args r => ⨆ (a : ℕ) (vs : ℕ) (ps : ℕ),
    ⌜args = [a, M.F, vs, C.verts.length, ps, C.ports.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ v ∈ C.verts, M.IsNode v → v ∈ C.ports)⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i)) * Assn.list vs C.verts * Assn.list ps C.ports

/-- The loop maintains the node-terminal implication on the processed prefix. -/
theorem checkedCellNodePorts_meets {w : ℕ} {p : Program} {f node findWord : ℕ}
    (hp : p.procs[f]? = some (checkedCellNodePorts node findWord))
    (hNode : Meets w p node (checkedIsNodeSpec w))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedCellNodePortsSpec w) := by
  have hFindSpec := find_meets (w := w) hFind
  sep_enter ⟨M, C⟩ with ha hv hp' hw hfit
  let ls := List.ofFn fun i => labCode (M.lab i)
  let good (x : ℕ) : Prop := M.IsNode x → x ∈ C.ports
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, M.F, vs, C.verts.length, ps, C.ports.length, i, r.1, r.2.1, r.2.2],
      i ≤ C.verts.length ∧ (∀ j < i, good (C.verts.getD j 0)),
      (20 * M.F + 20 * C.ports.length + 175) * (C.verts.length - i) + 5,
      [Assn.list a ls, Assn.list vs C.verts, Assn.list ps C.ports]⟩) with ⟨v, named, pos⟩
  · have hword := hfit C.verts[i] (List.getElem_mem hhi)
    sep_step
    sep_step from (M, C.verts[i])
    have hNamed : named_1 = 1 ↔ M.IsNode C.verts[i] := by assumption
    have hNext (hGood : good C.verts[i]) : ∀ j < i + 1, good (C.verts.getD j 0) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with h | rfl
      · exact hinv_1 _ h
      · simpa only [List.getD_eq_getElem _ _ hhi] using hGood
    subst v_1
    sep_step
    · sep_step from (C.ports, C.verts[i]) with hPos hBefore hHit
      have hMem := findResult_lt_iff_mem C.ports C.verts[i] _ hBefore hHit
      sep_step
      · sep_run
        · have hleft : (1 : ℤ) ≤ (C.verts.length : ℤ) - i := by wr_omega
          have hs := mul_le_mul_of_nonneg_left hleft
            (show (0 : ℤ) ≤ 20 * M.F + 20 * C.ports.length + 175 by positivity)
          push_cast
          wr_linarith only [hs]
        exact ⟨fun h => by wr_omega, fun hall => by
          have hm := hall _ (List.getElem_mem hhi) (hNamed.mp hcond)
          have := hMem.mpr hm
          wr_omega⟩
      · sep_run
        exact hNext (fun _ => hMem.mp (by wr_omega))
    · sep_run
      exact hNext (fun hn => (hcond (hNamed.mpr hn)).elim)
  · sep_run
    refine ⟨fun _ v hv' => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
    simpa only [List.getD_eq_getElem _ _ hi] using hinv_1 i (by wr_omega)

end MinorDecomp
