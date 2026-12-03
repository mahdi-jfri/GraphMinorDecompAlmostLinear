module

public import MinorDecomp.Drivers.SmallSocietyCellList
import WordRAM.Sep.Tactic

/-!
# Reading the part of a rendition after its map

The suffix has the outer face flag, the cell count and cell records, and a
single center word. Bound the count before calling the record scan.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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

end MinorDecomp
