module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Reading a degree from the rooted forest arrays

The extension program for GSW Lemma 7.1 stores a child count and
a parent word for each forest vertex. The parent sentinel is the vertex
count. A vertex with a parent below that count has one additional incident
forest edge. This file verifies that degree calculation. The relation of
these arrays to the mathematical forest is maintained by the extension
proof, rather than included in the arithmetic procedure's specification.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Degree encoded by the child counter and the parent-sentinel test. -/
def flatForestDegree (n : ℕ) (parents kids : List ℕ) (v : ℕ) : ℕ :=
  kids.getD v 0 + if parents.getD v 0 < n then 1 else 0

/-- Read the child counter and add one when the vertex has a parent. -/
wram_def flatReadForestDegree (fp, kp, n, v) {
  degree := mem[kp + v]
  parent := mem[fp + v]
  if parent < n { degree := degree + 1 }
  return degree
}

/-- The degree reader preserves both arrays. The computed degree must
fit in a word. -/
def flatReadForestDegreeSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (parents, kids, v) args => ⨆ (fp : ℕ) (kp : ℕ),
    ⌜args = [fp, kp, kids.length, v] ∧ parents.length = kids.length ∧
      v < kids.length ∧ flatForestDegree kids.length parents kids v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list fp parents * Assn.list kp kids
  post := fun (parents, kids, v) args ret => ⨆ (fp : ℕ) (kp : ℕ),
    ⌜args = [fp, kp, kids.length, v] ∧ ret = flatForestDegree kids.length parents kids v⌝ *
    Assn.list fp parents * Assn.list kp kids

/-- Reading one forest degree costs at most 30 steps. -/
theorem flatReadForestDegree_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some flatReadForestDegree) :
    Meets w p f ((flatReadForestDegreeSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨parents, kids, v⟩ with hlen hv hsmall hw
  have hpv : v < parents.length := hlen ▸ hv
  have hpk := List.getD_eq_getElem kids 0 hv
  have hpp := List.getD_eq_getElem parents 0 hpv
  dsimp only [flatForestDegree] at hsmall
  simp only [hpk, hpp] at hsmall
  dsimp only [Spec.withCost, flatReadForestDegreeSpec, flatForestDegree]
  simp only [hpk, hpp]
  sep_run
  split_ifs at hsmall <;> wr_omega

/-- The forest-degree reader has no random instructions. -/
theorem flatReadForestDegree_noRand : flatReadForestDegree.NoRand := by
  simp [flatReadForestDegree, Stmt.NoRand]

end

end MinorDecomp.Wall
