module

public import MinorDecomp.Drivers.SmallSocietyCells
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Membership in a cell record

Find a vertex ID in the cell vertex list or an edge ID in the cell edge list.
A repeated ID within one record still counts as membership of one cell.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Test either of the two ownership lists in a cell with verified layout. -/
wram_def checkedCellMember (findWord : ℕ) (a, key, useEdges) {
  plen := mem[a]
  vh := a + 1 + plen
  vlen := mem[vh]
  arr := vh + 1
  len := vlen
  if useEdges == 1 {
    eh := arr + vlen
    len := mem[eh]
    arr := eh + 1
  }
  atKey := findWord(arr, len, key)
  if atKey < len { return 1 } else { return 0 }
}

/-- Select the ownership list used by the membership scan. -/
def cellMemberWords (C : Cell) (useEdges : ℕ) : List ℕ :=
  if useEdges = 1 then C.edges else C.verts

/-- The local ownership test preserves the whole encoded cell. -/
def checkedCellMemberSpec (w : ℕ) : Spec (Cell × ℕ × ℕ) where
  pre := fun (C, key, useEdges) args => ⨆ a : ℕ,
    ⌜args = [a, key, useEdges] ∧ a + C.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a C.encode * $ ((20 * C.encode.length + 170 : ℕ) : ℤ)
  post := fun (C, key, useEdges) args r => ⨆ a : ℕ,
    ⌜args = [a, key, useEdges] ∧ r ≤ 1 ∧ (r = 1 ↔ key ∈ cellMemberWords C useEdges)⌝ *
    Assn.list a C.encode

/-- The packed array separates the cell's field lengths, field data, and face word. -/
theorem cell_encode_layout (C : Cell) (a : ℕ) :
    Assn.list a C.encode =
      (a ↦ C.ports.length) * Assn.list (a + 1) C.ports *
      ((a + 1 + C.ports.length) ↦ C.verts.length) *
      Assn.list (a + 1 + C.ports.length + 1) C.verts *
      ((a + 1 + C.ports.length + 1 + C.verts.length) ↦ C.edges.length) *
      Assn.list (a + 1 + C.ports.length + 1 + C.verts.length + 1) C.edges *
      ((a + 1 + C.ports.length + 1 + C.verts.length + 1 + C.edges.length) ↦ C.face) := by
  simp only [Cell.encode, List.append_assoc, encList, Assn.list_append, Assn.list_cons,
    List.length_cons]
  ac_rfl

/-- Bounds for all the field offsets follow from the full layout. -/
theorem cell_encode_length (C : Cell) :
    C.encode.length = C.ports.length + C.verts.length + C.edges.length + 4 := by
  simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-- A cell contributes one membership bit even if it contains the same ID more than once. -/
theorem checkedCellMember_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedCellMember findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedCellMemberSpec w) := by
  have hCall := find_meets (w := w) hFind
  sep_enter ⟨C, key, useEdges⟩ with ha hw
  have hl := cell_encode_length C
  sep_apply cell_encode_layout C a
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  · sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (C.edges, key) with _ hLe hBefore hHit
    have hm := findResult_lt_iff_mem _ _ _ hBefore hHit
    sep_apply (cell_encode_layout C a).symm
    sep_run
    all_goals
      simp only [cellMemberWords, ite_eq_left hcond, ← hm, ← hlen]
      first | exact ⟨fun _ => hcond_1, fun _ => trivial⟩
            | simp [Nat.not_lt.mpr hcond_1]
  · sep_step
    sep_step from (C.verts, key) with _ hLe hBefore hHit
    have hm := findResult_lt_iff_mem _ _ _ hBefore hHit
    sep_apply (cell_encode_layout C a).symm
    sep_run
    all_goals
      simp only [cellMemberWords, ite_eq_right hcond, ← hm, ← hvlen]
      first | exact ⟨fun _ => hcond_1, fun _ => trivial⟩
            | simp [Nat.not_lt.mpr hcond_1]

end MinorDecomp
