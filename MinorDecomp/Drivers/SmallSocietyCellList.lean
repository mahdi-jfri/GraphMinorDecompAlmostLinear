module

public import MinorDecomp.Drivers.SmallSocietyCells
public import MinorDecomp.Drivers.SmallSocietyPathList
import WordRAM.Sep.Tactic

/-!
# Reading a list of rendition cells

The same bounded record scan used for paths can read cell layouts.
The final cursor separates the cell encodings from the center word.
-/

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

end MinorDecomp
