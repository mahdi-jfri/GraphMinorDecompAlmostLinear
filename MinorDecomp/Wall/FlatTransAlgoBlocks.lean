module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Testing clean blocks in the flat-transaction algorithm

The deletion branch of `OrthTransData.jump_elim`, used in the proof of
GSW Lemma 7.1 (arXiv:2504.02532v1), partitions the columns into fixed-width
blocks and keeps blocks missing the marked columns. This file tests one such
block. Zero marks mean unmarked columns. The procedure preserves the whole
array, so successive tests can share it by the frame rule.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Test whether a fixed-width block has no marked column. -/
wram_def flatBlockClean (a, start, width) {
  for i in 0 .. width {
    if mem[a + (start + i)] { return 0 }
  }
  return 1
}

/-- The clean-block test used by `jump_elim` in GSW Lemma 7.1.
The returned word is one exactly when every mark in the block is zero.
It returns zero only with a nonzero mark in that block. -/
def flatBlockCleanSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (marks, start, width) args => ⨆ a : ℕ,
    ⌜args = [a, start, width] ∧ 1 < 2 ^ w ∧
      start + width ≤ marks.length ∧ a + marks.length < 2 ^ w⌝ *
    Assn.list a marks
  post := fun (marks, start, width) args v => ⨆ a : ℕ,
    ⌜args = [a, start, width] ∧ v ≤ 1 ∧
      (v = 1 ↔ ∀ d < width, marks.getD (start + d) 0 = 0) ∧
      (v = 0 → ∃ d < width, marks.getD (start + d) 0 ≠ 0)⌝ *
    Assn.list a marks

/-- The clean-block test takes at most `30 * width + 30` steps. -/
theorem flatBlockClean_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatBlockClean) :
    Meets w p f ((flatBlockCleanSpec w).withCost fun x _ => 30 * x.2.2 + 30) := by
  sep_enter ⟨marks, start, width⟩ with hw hbound haddr
  sep_for fun i => ⟨[a, start, width, i],
    i ≤ width ∧ ∀ d < i, marks.getD (start + d) 0 = 0,
    20 * (width - i) + 10, [Assn.list a marks]⟩
  · have hidx : start + i < marks.length := by wr_omega
    have hget := List.getD_eq_getElem marks 0 hidx
    sep_run
    · constructor
      · intro h; wr_omega
      · intro hall
        have hz := hall i hhi
        rw [hget] at hz
        exact (hcond hz).elim
    · intro _
      exact ⟨i, hhi, by simpa only [hget] using hcond⟩
    · intro d hd
      rcases Nat.lt_or_ge d i with hdi | hdi
      · exact hinv_1 d hdi
      · have heq : d = i := by wr_omega
        rw [heq, hget]
        exact hcond
  · sep_run
    exact ⟨fun _ => hinv_1, fun _ => rfl⟩

/-- The mark of a clean column block is one, and the mark of a dirty block is zero. -/
def flatBlockFlag (marks : List ℕ) (start width : ℕ) : ℕ :=
  if (List.range width).all (fun d => marks.getD (start + d) 0 == 0) then 1 else 0

/-- Meaning of the clean-block mark. -/
theorem flatBlockFlag_eq_one_iff (marks : List ℕ) (start width : ℕ) :
    flatBlockFlag marks start width = 1 ↔
      ∀ d < width, marks.getD (start + d) 0 = 0 := by
  simp [flatBlockFlag, List.all_eq_true]

/-- Convert the clean-block test's postcondition to its computed mark. -/
theorem flatBlockFlag_eq_of_result {marks : List ℕ} {start width v : ℕ}
    (hv : v ≤ 1)
    (h : v = 1 ↔ ∀ d < width, marks.getD (start + d) 0 = 0) :
    v = flatBlockFlag marks start width := by
  by_cases hall : ∀ d < width, marks.getD (start + d) 0 = 0
  · exact (h.mpr hall).trans ((flatBlockFlag_eq_one_iff _ _ _).mpr hall).symm
  · have hn : v ≠ 1 := fun he => hall (h.mp he)
    have hnflag : flatBlockFlag marks start width ≠ 1 :=
      fun he => hall ((flatBlockFlag_eq_one_iff _ _ _).mp he)
    have hb : flatBlockFlag marks start width ≤ 1 := by
      unfold flatBlockFlag; split <;> wr_omega
    wr_omega

/-- Marks for the fixed partition used in the deletion branch of `jump_elim`. -/
def flatBlockFlags (marks : List ℕ) (width blocks : ℕ) : List ℕ :=
  List.ofFn fun j : Fin blocks => flatBlockFlag marks (j.1 * width) width

/-- Test every block of the fixed partition in the flat-transaction algorithm. -/
wram_def flatMarkBlocks (cleanP : ℕ) (a, width, blocks, out) {
  flag := 0
  for i in 0 .. blocks {
    flag := cleanP(a, i * width, width)
    mem[out + i] := flag
    flag := 0
  }
  return 0
}

/-- Mark all blocks, preserving the column marks and replacing the output buffer.
All parameters are read at run time. The blocks must fit in the column array. -/
def flatMarkBlocksSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (marks, width, blocks, old) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, width, blocks, out] ∧ 1 < 2 ^ w ∧
      blocks * width ≤ marks.length ∧ old.length = blocks ∧
      a + marks.length < 2 ^ w ∧ out + blocks < 2 ^ w⌝ *
    Assn.list a marks * Assn.list out old
  post := fun (marks, width, blocks, _) args v => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, width, blocks, out] ∧ v = 0⌝ *
    Assn.list a marks * Assn.list out (flatBlockFlags marks width blocks)

/-- Marking the partition takes linear time in the number of tested columns and blocks. -/
theorem flatMarkBlocks_meets {w : ℕ} {p : Program} {f cleanP : ℕ}
    (hp : p.procs[f]? = some (flatMarkBlocks cleanP))
    (hclean : Meets w p cleanP ((flatBlockCleanSpec w).withCost fun x _ =>
      30 * x.2.2 + 30)) :
    Meets w p f ((flatMarkBlocksSpec w).withCost fun x _ =>
      x.2.2.1 * (30 * x.2.1 + 80) + 30) := by
  sep_enter ⟨marks, width, blocks, old⟩ with hw hbound hlen haddr hout
  let flags := flatBlockFlags marks width blocks
  have hflags : flags.length = blocks := by simp [flags, flatBlockFlags]
  sep_step
  sep_for fun i => ⟨[a, width, blocks, out, 0, i], i ≤ blocks,
    (blocks - i) * (30 * width + 60) + 10,
    [Assn.list a marks, Assn.list out (flags.take i ++ old.drop i)]⟩
  · have hiwidth : i * width + width ≤ marks.length := by
      have hm := Nat.mul_le_mul_right width (show i + 1 ≤ blocks by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      exact le_trans hm hbound
    sep_step from (marks, i * width, width) with hflag hiff hmiss
    have hval : flag = flags[i]'(by wr_omega) := by
      rw [flatBlockFlag_eq_of_result hflag hiff]
      simp [flags, flatBlockFlags]
    sep_step
    rw [WordRAM.Std.set_take_append_drop (by wr_omega : i < flags.length)
      (by wr_omega : flags.length ≤ old.length) hval.symm]
    sep_run
  · sep_run
    rw [WordRAM.Std.take_append_drop_eq (by wr_omega : flags.length ≤ blocks)
      (by wr_omega : old.length ≤ blocks)]

end

end MinorDecomp.Wall
