module

public import MinorDecomp.Wall.FlatTransAlgoFillBlock
public import MinorDecomp.Wall.FlatTransAlgoDegree
public import MinorDecomp.Wall.FlatTransAlgoLeafHistory
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Initializing the forest search arrays

The Gallai pass used by GSW Lemma 7.1 starts with an empty
forest and no blocked columns. A parent equal to the vertex count is the
root sentinel. The standard fill program initializes that sentinel, zero
child counts, zero active marks, and zero column marks. The resulting
encoded degrees and leaf history are empty.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Initialize the three vertex arrays and the leaf-column marks. -/
wram_def flatInitForest (fillP : ℕ) (fp, kp, ap, bp, n, cols) {
  unused := fillP(fp, n, n)
  unused := fillP(kp, n, 0)
  unused := fillP(ap, n, 0)
  unused := fillP(bp, cols, 0)
  return 0
}

/-- Arbitrary old contents are replaced by the empty forest representation. -/
def flatInitForestSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, cols) args => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (bp : ℕ),
    ⌜args = [fp, kp, ap, bp, n, cols] ∧ 1 < 2 ^ w⌝ *
    Assn.block fp n * Assn.block kp n * Assn.block ap n * Assn.block bp cols
  post := fun (n, cols) args ret => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (bp : ℕ),
    ⌜args = [fp, kp, ap, bp, n, cols] ∧ ret = 0⌝ *
    Assn.list fp (List.replicate n n) * Assn.list kp (List.replicate n 0) *
    Assn.list ap (List.replicate n 0) * Assn.list bp (List.replicate cols 0)

/-- Initializing the forest takes at most `42n + 14cols + 100` steps. -/
theorem flatInitForest_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hproc : p.procs[f]? = some (flatInitForest fillP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10)) :
    Meets w p f ((flatInitForestSpec w).withCost fun x _ => 42 * x.1 + 14 * x.2 + 100) := by
  sep_enter ⟨n, cols⟩ with hw
  sep_step from (n, n)
  sep_step from (n, 0)
  sep_step from (n, 0)
  sep_step from (cols, 0)
  sep_run

/-- Every initial vertex degree is zero. -/
theorem flatInitForest_degree {n v : ℕ} (hv : v < n) :
    flatForestDegree n (List.replicate n n) (List.replicate n 0) v = 0 := by
  simp only [flatForestDegree, List.getD_replicate 0 hv, List.getD_replicate n hv, Nat.lt_irrefl, ↓reduceIte,
    Nat.add_zero]


/-- Zero column marks represent exactly the empty leaf-column history. -/
theorem flatInitForest_history {cols : ℕ} (j : Fin cols) :
    (List.replicate cols 0).getD j.1 0 ≠ 0 ↔
      ∃ i ∈ (∅ : Finset (Fin cols)), ¬ SeqIndep i j := by
  simp

end

end MinorDecomp.Wall
