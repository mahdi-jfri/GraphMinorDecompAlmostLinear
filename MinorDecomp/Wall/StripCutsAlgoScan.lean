module

public import WordRAM.Std.Search
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Choosing a strip that misses the guards

The last scan in Lemma 10.6 (Section 10) chooses a block
that no guard meets. The caller supplies one word per block, with zero meaning
that no guard meets it. The counting argument supplies a zero entry. This file
implements the scan using the standard library's linear search. Constructing the
block marks and proving the counting bound are separate from this scan.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Scan the block marks in Lemma 10.6, returning the first zero entry. -/
wram_def stripGuardScan (findP : ℕ) (a, n) {
  hit := findP(a, n, 0)
  return hit
}

/-- Specification of the final scan in Lemma 10.6. The marks are preserved.
A zero entry must exist. The returned index is the first zero entry.
The cost is at most `20 * marks.length + 40` machine steps. -/
def stripGuardScanSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun marks args => ⨆ a : ℕ,
    ⌜args = [a, marks.length] ∧ 1 < 2 ^ w ∧
      (∃ j < marks.length, marks.getD j 0 = 0)⌝ *
    Assn.list a marks
  post := fun marks args v => ⨆ a : ℕ,
    ⌜args = [a, marks.length] ∧ v < marks.length ∧ marks.getD v 0 = 0 ∧
      (∀ j < v, marks.getD j 0 ≠ 0)⌝ * Assn.list a marks

/-- The standard linear search implements the guard-block scan of Lemma 10.6. -/
theorem stripGuardScan_meets {w : ℕ} {p : Program} {f findP : ℕ}
    (hp : p.procs[f]? = some (stripGuardScan findP))
    (hfind : Meets w p findP
      ((WordRAM.Std.findSpec w).withCost fun x _ => 20 * x.1.length + 20)) :
    Meets w p f ((stripGuardScanSpec w).withCost fun marks _ =>
      20 * marks.length + 40) := by
  sep_enter marks with hw hex
  sep_step from (marks, 0)
  obtain ⟨j, hj, hz⟩ := hex
  have hlt : hit < marks.length := by
    by_contra hn
    have heq : hit = marks.length := by wr_omega
    have := h_1 j (by wr_omega)
    exact this hz
  sep_run

/-- One module supplies the scan and its standard-library search, for all block counts. -/
def stripGuardScanMod : Module String :=
  ⟨[("strip_guard_scan", fun idx => stripGuardScan (idx "strip_guard_find")),
    ("strip_guard_find", fun _ => WordRAM.Std.find)]⟩

/-- The guard scan is available in every program placing its module. -/
theorem stripGuardScanMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : stripGuardScanMod.Placed p idx) :
    Meets w p (idx "strip_guard_scan")
      ((stripGuardScanSpec w).withCost fun marks _ => 20 * marks.length + 40) := by
  apply stripGuardScan_meets
  · exact hp.get (n := "strip_guard_scan")
      (b := fun idx => stripGuardScan (idx "strip_guard_find")) (by first | mem_step | simp [stripGuardScanMod])
  · exact WordRAM.Std.find_meets (hp.get (n := "strip_guard_find")
      (b := fun _ => WordRAM.Std.find) (by first | mem_step | simp [stripGuardScanMod]))

/-- The scan module is deterministic and its procedure names are distinct. -/
theorem stripGuardScanMod_deterministic :
    stripGuardScanMod.NoRand ∧ stripGuardScanMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [stripGuardScanMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp [stripGuardScan, WordRAM.Std.find, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
