module

public import MinorDecomp.Wall.FlatTransAlgoMaskPrefix
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Reading column labels through the original-vertex array

The induced-subgraph program renumbers the inner graph. The forest pass
needs its terminal column labels in that new order. This program gathers
one label per represented vertex through the standard original-vertex array.
It also applies to the second graph after deleting the first cut.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Gather the original labels in the induced graph's vertex order. -/
wram_def flatGatherLabels (base, orig, out, n) {
  for i in 0 .. n {
    site := mem[orig + i]
    value := mem[base + site]
    mem[out + i] := value
    site := 0
    value := 0
  }
  return 0
}

/-- The output contains the label of every original vertex in index order. -/
def flatGatherLabelsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (labels, indices, initial) args => ⨆ (base : ℕ) (orig : ℕ) (out : ℕ),
    ⌜args = [base, orig, out, indices.length] ∧ initial.length = indices.length ∧
      (∀ v ∈ indices, v < labels.length) ∧ base + labels.length < 2 ^ w ∧
      orig + indices.length < 2 ^ w ∧ out + indices.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list base labels * Assn.list orig indices * Assn.list out initial
  post := fun (labels, indices, initial) args ret => ⨆ (base : ℕ) (orig : ℕ) (out : ℕ),
    ⌜args = [base, orig, out, indices.length] ∧ ret = 0⌝ *
      Assn.list base labels * Assn.list orig indices *
      Assn.list out (flatWriteMaskPrefix (fun i => labels.getD (indices.getD i 0) 0)
        initial indices.length)

/-- Gathering labels takes at most `50 * indices.length + 50` steps. -/
theorem flatGatherLabels_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatGatherLabels) :
    Meets w p f ((flatGatherLabelsSpec w).withCost fun x _ => 50 * x.2.1.length + 50) := by
  sep_enter ⟨labels, indices, initial⟩ with hlen hindices hbase horig hout hw
  let value := fun i => labels.getD (indices.getD i 0) 0
  sep_for fun i => ⟨[base, orig, out, indices.length, i, 0, 0], i ≤ indices.length,
    40 * (indices.length - i) + 10,
    [Assn.list base labels, Assn.list orig indices,
      Assn.list out (flatWriteMaskPrefix value initial i)]⟩
  · have hsite : indices.getD i 0 < labels.length := by
      rw [List.getD_eq_getElem _ _ hhi]
      exact hindices _ (List.getElem_mem hhi)
    have hsiteElem := hindices _ (List.getElem_mem hhi)
    have hsize := (flatWriteMaskPrefix_length value initial i).trans hlen
    simp only [flatWriteMaskPrefix]
    sep_run
    congr 1
    rw [hvalue_1]
    simp only [value, List.getD_eq_getElem _ _ hhi,
      List.getD_eq_getElem _ _ hsiteElem]
  · sep_run

/-- Gathering labels is deterministic. -/
theorem flatGatherLabels_noRand : flatGatherLabels.NoRand := by
  decide

/-- Every gathered output entry is the corresponding original label. -/
theorem flatGatherLabels_getD (labels indices initial : List ℕ)
    (hlen : initial.length = indices.length) {i : ℕ} (hi : i < indices.length) :
    (flatWriteMaskPrefix (fun j => labels.getD (indices.getD j 0) 0)
      initial indices.length).getD i 0 = labels.getD (indices.getD i 0) 0 :=
  flatWriteMaskPrefix_getD _ _ hi (Nat.le_of_eq hlen.symm)

/-- A single uniform procedure gathers labels for every induced graph. -/
def flatGatherLabelsMod : Module String :=
  ⟨[("flat_gather_labels", fun _ => flatGatherLabels)]⟩

/-- A placing program satisfies the gathering specification with its linear cost. -/
theorem flatGatherLabelsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatGatherLabelsMod.Placed p idx) :
    Meets w p (idx "flat_gather_labels")
      ((flatGatherLabelsSpec w).withCost fun x _ => 50 * x.2.1.length + 50) :=
  flatGatherLabels_meets (hp.get (n := "flat_gather_labels")
    (b := fun _ => flatGatherLabels) (by first | mem_step | simp [flatGatherLabelsMod]))

/-- The gathering module is deterministic and its procedure names are distinct. -/
theorem flatGatherLabelsMod_deterministic :
    flatGatherLabelsMod.NoRand ∧ flatGatherLabelsMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatGatherLabelsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst pair
    exact flatGatherLabels_noRand
  · decide

end

end MinorDecomp.Wall
