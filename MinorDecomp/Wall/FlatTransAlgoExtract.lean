module

public import MinorDecomp.Wall.FlatTransAlgoCount
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The clean-block extraction procedure in GSW Lemma 7.1

The deletion branch of `OrthTransData.jump_elim` in GSW Lemma 7.1
(arXiv:2504.02532v1) partitions the columns into `M + k` blocks of width `B`,
marks the clean blocks, and keeps them in order. This file composes the two
verified scans. The marked-column bound implies that the output contains at
least `k` starts.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Mark the fixed partition and collect its clean block starts. -/
wram_def flatExtractCleanBlocks (markP collectP : ℕ) (a, width, blocks, tmp, out) {
  unused := markP(a, width, blocks, tmp)
  count := collectP(tmp, blocks, width, out)
  return count
}

/-- Input and output for the clean-block extraction step in `jump_elim`.
The set `Y` is represented by nonzero entries of `marks`. All three arrays
have separate ownership. No graph-search result is assumed by this spec. -/
def flatExtractCleanBlocksSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × Finset ℕ × List ℕ × List ℕ) where
  pre := fun (marks, B, M, k, Y, oldFlags, oldStarts) args =>
    ⨆ (a : ℕ) (tmp : ℕ) (out : ℕ),
    ⌜args = [a, B, M + k, tmp, out] ∧ 1 ≤ B ∧
      (M + k) * B ≤ marks.length ∧ Y.card ≤ M ∧
      (∀ i < marks.length, marks.getD i 0 ≠ 0 ↔ i ∈ Y) ∧
      oldFlags.length = M + k ∧ oldStarts.length = M + k ∧
      a + marks.length < 2 ^ w ∧ tmp + (M + k) < 2 ^ w ∧
      out + (M + k) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a marks * Assn.list tmp oldFlags * Assn.list out oldStarts
  post := fun (marks, B, M, k, _, _, oldStarts) args v =>
    ⨆ (a : ℕ) (tmp : ℕ) (out : ℕ),
    let flags := flatBlockFlags marks B (M + k)
    let starts := flatCleanStartsPrefix flags B (M + k)
    ⌜args = [a, B, M + k, tmp, out] ∧ v = starts.length ∧ k ≤ v⌝ *
    Assn.list a marks * Assn.list tmp flags *
    Assn.list out (starts ++ oldStarts.drop starts.length)

/-- The clean-block extraction step runs in linear time in the tested columns
and blocks, with the explicit bound `(M + k) * (30 * B + 140) + 100`. -/
theorem flatExtractCleanBlocks_meets {w : ℕ} {p : Program} {f markP collectP : ℕ}
    (hp : p.procs[f]? = some (flatExtractCleanBlocks markP collectP))
    (hmark : Meets w p markP ((flatMarkBlocksSpec w).withCost fun x _ =>
      x.2.2.1 * (30 * x.2.1 + 80) + 30))
    (hcollect : Meets w p collectP ((flatCollectBlocksSpec w).withCost fun x _ =>
      40 * x.1.length + 30)) :
    Meets w p f ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
      (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100) := by
  sep_enter ⟨marks, B, M, k, Y, oldFlags, oldStarts⟩ with
    hB hbound hY hmarks hflen hslen haddr htmp hout hw
  have hflags : (flatBlockFlags marks B (M + k)).length = M + k := by
    simp [flatBlockFlags]
  have hprod : (flatBlockFlags marks B (M + k)).length * B < 2 ^ w := by
    rw [hflags]
    wr_omega
  have hcount := flatCleanStarts_count hB hbound Y hY hmarks
  sep_step from (marks, B, M + k, oldFlags)
  sep_step from (flatBlockFlags marks B (M + k), B, oldStarts)
  rw [hflags] at hcount_1
  rw [hflags]
  sep_run

/-- One module implements the clean-block extraction step for all parameter values. -/
def flatExtractBlocksMod : Module String :=
  ⟨[("flat_extract_clean_blocks", fun idx => flatExtractCleanBlocks
      (idx "flat_mark_blocks") (idx "flat_collect_blocks")),
    ("flat_block_clean", fun _ => flatBlockClean),
    ("flat_mark_blocks", fun idx => flatMarkBlocks (idx "flat_block_clean")),
    ("flat_collect_blocks", fun _ => flatCollectBlocks)]⟩

/-- The extraction module meets its specification in every placing program. -/
theorem flatExtractBlocksMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatExtractBlocksMod.Placed p idx) :
    Meets w p (idx "flat_extract_clean_blocks")
      ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
        (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100) := by
  apply flatExtractCleanBlocks_meets
  · exact hp.get (n := "flat_extract_clean_blocks")
      (b := fun idx => flatExtractCleanBlocks (idx "flat_mark_blocks")
        (idx "flat_collect_blocks")) (by first | mem_step | simp [flatExtractBlocksMod])
  · apply flatMarkBlocks_meets
    · exact hp.get (n := "flat_mark_blocks")
        (b := fun idx => flatMarkBlocks (idx "flat_block_clean")) (by first | mem_step | simp [flatExtractBlocksMod])
    · exact flatBlockClean_meets (hp.get (n := "flat_block_clean")
        (b := fun _ => flatBlockClean) (by first | mem_step | simp [flatExtractBlocksMod]))
  · exact flatCollectBlocks_meets (hp.get (n := "flat_collect_blocks")
      (b := fun _ => flatCollectBlocks) (by first | mem_step | simp [flatExtractBlocksMod]))

/-- The extraction module is deterministic and has distinct procedure names. -/
theorem flatExtractBlocksMod_deterministic :
    flatExtractBlocksMod.NoRand ∧ flatExtractBlocksMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatExtractBlocksMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      simp [flatExtractCleanBlocks, flatCollectBlocks, flatMarkBlocks, flatBlockClean,
        forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
