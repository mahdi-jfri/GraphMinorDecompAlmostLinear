module

public import MinorDecomp.Wall.FlatTransAlgoBlocks
import Mathlib.Data.List.Range
import MinorDecomp.Wram.FastArithHook

/-!
# Collecting the clean blocks of a transaction

The deletion branch of `OrthTransData.jump_elim` in GSW Lemma 7.1
(arXiv:2504.02532v1) keeps the clean blocks of the fixed partition in their
original order. This file scans the block flags and writes their start indices.
The scan has linear cost in the number of blocks. It does not search the graph.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Starts of the clean blocks among the first `i` flags, in increasing block order. -/
def flatCleanStartsPrefix (flags : List ℕ) (width : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 =>
    if flags.getD i 0 ≠ 0 then flatCleanStartsPrefix flags width i ++ [i * width]
    else flatCleanStartsPrefix flags width i

/-- A scan of `i` flags emits at most `i` starts. -/
theorem flatCleanStartsPrefix_length_le (flags : List ℕ) (width i : ℕ) :
    (flatCleanStartsPrefix flags width i).length ≤ i := by
  induction i with
  | zero => simp [flatCleanStartsPrefix]
  | succ i ih =>
    simp only [flatCleanStartsPrefix]
    split
    · simp only [List.length_append, List.length_singleton]; wr_omega
    · exact le_trans ih (Nat.le_succ _)

/-- The recursive prefix is the filtered fixed partition used in `jump_elim`. -/
theorem flatCleanStartsPrefix_eq (flags : List ℕ) (width i : ℕ) :
    flatCleanStartsPrefix flags width i =
      ((List.range i).filter (fun j => flags.getD j 0 != 0)).map (· * width) := by
  induction i with
  | zero => simp [flatCleanStartsPrefix]
  | succ i ih =>
    rw [List.range_succ, List.filter_append, List.map_append]
    rw [flatCleanStartsPrefix, ih]
    by_cases h : flags.getD i 0 = 0
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, List.filter_nil, List.map_nil, List.append_nil]
    · have hb : (flags.getD i 0 != 0) = true := by exact bne_iff_ne.mpr h
      simp only [List.filter_cons, hb, List.filter_nil]
      split
      · rfl
      · contradiction

private theorem flatCollect_store (xs old : List ℕ) (v : ℕ) (h : xs.length < old.length) :
    (xs ++ old.drop xs.length).set xs.length v =
      (xs ++ [v]) ++ old.drop (xs.length + 1) := by
  rw [List.set_append_right _ _ (by simp), Nat.sub_self,
    List.drop_eq_getElem_cons h, List.set_cons_zero, List.append_assoc]
  rfl

/-- Collect all clean block starts from an array of block flags. -/
wram_def flatCollectBlocks (a, blocks, width, out) {
  count := 0
  for i in 0 .. blocks {
    if mem[a + i] {
      mem[out + count] := i * width
      count := count + 1
    }
  }
  return count
}

/-- The output starts occupy the returned-length prefix of the output buffer.
The remaining buffer and the flag array are preserved. -/
def flatCollectBlocksSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun (flags, width, old) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, flags.length, width, out] ∧ 1 < 2 ^ w ∧
      old.length = flags.length ∧ flags.length * width < 2 ^ w ∧
      a + flags.length < 2 ^ w ∧ out + old.length < 2 ^ w⌝ *
    Assn.list a flags * Assn.list out old
  post := fun (flags, width, old) args v => ⨆ (a : ℕ) (out : ℕ),
    let starts := flatCleanStartsPrefix flags width flags.length
    ⌜args = [a, flags.length, width, out] ∧ v = starts.length⌝ *
    Assn.list a flags * Assn.list out (starts ++ old.drop starts.length)

/-- The clean-block collection scan takes at most `40 * flags.length + 30` steps. -/
theorem flatCollectBlocks_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatCollectBlocks) :
    Meets w p f ((flatCollectBlocksSpec w).withCost fun x _ => 40 * x.1.length + 30) := by
  sep_enter ⟨flags, width, old⟩ with hw hlen hprod haddr hout
  sep_step
  sep_for fun i =>
    let starts := flatCleanStartsPrefix flags width i
    ⟨[a, flags.length, width, out, starts.length, i], i ≤ flags.length,
      30 * (flags.length - i) + 10,
      [Assn.list a flags, Assn.list out (starts ++ old.drop starts.length)]⟩
  · have hcount := flatCleanStartsPrefix_length_le flags width i
    have hstart : i * width < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right width (Nat.le_of_lt hhi)) hprod
    have hget := List.getD_eq_getElem flags 0 hhi
    sep_step
    · have hne : flags.getD i 0 ≠ 0 := by simpa only [hget] using hcond
      have hnext : flatCleanStartsPrefix flags width (i + 1) =
          flatCleanStartsPrefix flags width i ++ [i * width] := by
        rw [flatCleanStartsPrefix]
        split
        · rfl
        · contradiction
      sep_step
      rw [flatCollect_store _ old _ (by wr_omega)]
      rw [hnext]
      simp only [List.length_append, List.length_singleton]
      sep_run
    · have hz : flags.getD i 0 = 0 := by simpa only [hget] using hcond
      have hnext : flatCleanStartsPrefix flags width (i + 1) =
          flatCleanStartsPrefix flags width i := by
        rw [flatCleanStartsPrefix]
        split
        · contradiction
        · rfl
      rw [hnext]
      sep_run
  · sep_run

end

end MinorDecomp.Wall
