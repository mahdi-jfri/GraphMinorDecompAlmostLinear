module

public import MinorDecomp.Wall.Claim13AEscapeAlgo
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linking the existing escape search for forest extensions

GSW Lemma 7.1 uses the verified escape search from Claim 13.A.
This file packages its existing BFS, adjacency scan, and reconstruction
procedures under distinct module names. It proves their linked correctness,
linear cost, and determinism without changing their implementations.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- The existing escape-search procedures, with names for the extension module. -/
def flatEscapeMod : Module String :=
  ⟨[("flat_escape_bfs", fun idx => escapeBfs (idx "flat_escape_scan") (idx "flat_escape_reconstruct")),
    ("flat_escape_scan", fun _ => escapeScan),
    ("flat_escape_reconstruct", fun _ => escapeReconstruct)]⟩

/-- Every placing program implements the existing escape-search specification. -/
theorem flatEscapeMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatEscapeMod.Placed p idx) :
    Meets w p (idx "flat_escape_bfs") ((escapeBfsSpec w).withCost fun x _ =>
      escapeBfsCost x.1.n x.1.m) := by
  apply escapeBfs_meets
  · exact hp.get (n := "flat_escape_bfs")
      (b := fun idx => escapeBfs (idx "flat_escape_scan") (idx "flat_escape_reconstruct"))
      (by first | mem_step | simp [flatEscapeMod])
  · exact escapeScan_meets (hp.get (n := "flat_escape_scan")
      (b := fun _ => escapeScan) (by first | mem_step | simp [flatEscapeMod]))
  · exact escapeReconstruct_meets (hp.get (n := "flat_escape_reconstruct")
      (b := fun _ => escapeReconstruct) (by first | mem_step | simp [flatEscapeMod]))

/-- The escape module has no random instructions and has distinct names. -/
theorem flatEscapeMod_deterministic : flatEscapeMod.NoRand ∧ flatEscapeMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatEscapeMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [escapeBfs, escapeScan, escapeReconstruct, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
