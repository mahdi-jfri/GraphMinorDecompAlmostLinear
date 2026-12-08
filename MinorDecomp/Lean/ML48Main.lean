module

public import MinorDecomp.Lean.ML48Wrap
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.8 as a module

This file proves the contract `MainLemma48` of `MainLemmaSpecs.lean`: one module whose entry
`"ml48"` meets the stage spec `ml48Spec` with the constant `5000`. So the output is a lean tree
decomposition of width at most `k`, written as `D.encode`, and the time is
`5000 ((k + rank(G) + 1) (‖G‖ + 1) + ∑_t ‖𝒯_t‖)`, which is the bound
`O((k + rank(G)) ‖G‖ + ∑_t ‖𝒯_t‖)` of the paper.

The module links three parts: the library procedures that the stage calls (`ml48LibMod`), the
module `combineMainMod`, and the procedures of the stage (`ml48StageMod`). We
do not link `arrayMod` itself, because it has a procedure `"fill"`, and so has `combineMainMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-- The library procedures that the stage calls: copies, prefix sums and the adjacency build. -/
def ml48LibMod : Module String :=
  ⟨[("copy", fun _ => copy), ("copySlice", fun _ => copySlice),
    ("prefixSums", fun _ => prefixSums), ("adjCount", fun _ => adjCount),
    ("adjFill", fun _ => adjFill),
    ("adjBuild", fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))]⟩

/-- The procedures of the stage: the second forms of the records, the output, and the
wrapper. -/
def ml48StageMod : Module String :=
  ⟨[("ml48Swap", fun _ => ml48Swap),
    ("ml48Bags", fun idx => ml48Bags (idx "copySlice")),
    ("ml48One", fun idx => ml48One (idx "copy") (idx "ml48Swap") (idx "ml48Bags") (idx "adjBuild")),
    ("ml48Conv", fun idx => ml48Conv (idx "ml48One")),
    ("ml48Out", fun idx => ml48Out (idx "copySlice")),
    ("ml48", fun idx => ml48Wrap (idx "ml48Conv") (idx "combineMain") (idx "ml48Out"))]⟩

/-- The modules that Main Lemma 4.8 uses. -/
def ml48Mods : List (Module String) := [ml48LibMod, combineMainMod, ml48StageMod]

/-- **The module of Main Lemma 4.8.** Its entry is `"ml48"`. -/
def ml48Module : Module String := ⟨linkProcs ml48Mods⟩

theorem ml48Module_noRand : ml48Module.NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  simp only [ml48Mods, List.mem_cons, List.not_mem_nil, or_false] at hm
  have h : m.NoRand := by
    rcases hm with rfl | rfl | rfl
    · unfold ml48LibMod; wram_no_rand
    · exact combineMainMod_noRand
    · unfold ml48StageMod; wram_no_rand
  exact h q hqm idx

set_option maxRecDepth 20000 in
theorem ml48Module_names_nodup : ml48Module.names.Nodup := by
  fast_names_nodup

set_option maxRecDepth 20000 in
theorem ml48_mem_names : "ml48" ∈ ml48Module.names := by
  fast_names_mem

/-- **Main Lemma 4.8** (`the:highlevel:leanimplication`) as a
module, with the constant `5000`. -/
theorem mainLemma48 : MainLemma48 := by
  refine ⟨5000, ml48Module, "ml48", ml48Module_noRand, ml48Module_names_nodup, ml48_mem_names,
    ?_⟩
  intro w p idx hP
  have hpl : ∀ m ∈ ml48Mods, m.Placed p idx :=
    fun m hm n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have hlib := hpl ml48LibMod (by first | mem_step | simp [ml48Mods])
  have hcm := hpl combineMainMod (by first | mem_step | simp [ml48Mods])
  have hst := hpl ml48StageMod (by first | mem_step | simp [ml48Mods])
  have hsl := copySlice_meets (w := w)
    (hlib.get (n := "copySlice") (by unfold ml48LibMod; wram_module_mem))
  have hone := ml48One_meets (w := w)
    (hst.get (n := "ml48One") (by unfold ml48StageMod; wram_module_mem))
    (copy_meets (hlib.get (n := "copy") (by unfold ml48LibMod; wram_module_mem)))
    (ml48Swap_meets (hst.get (n := "ml48Swap") (by unfold ml48StageMod; wram_module_mem)))
    (ml48Bags_meets (hst.get (n := "ml48Bags") (by unfold ml48StageMod; wram_module_mem)) hsl)
    (fun hw => adjBuild_meets
      (hlib.get (n := "adjBuild") (by unfold ml48LibMod; wram_module_mem))
      (adjCount_meets hw (hlib.get (n := "adjCount") (by unfold ml48LibMod; wram_module_mem)))
      (prefixSums_meets (hlib.get (n := "prefixSums") (by unfold ml48LibMod; wram_module_mem)))
      (adjFill_meets hw (hlib.get (n := "adjFill") (by unfold ml48LibMod; wram_module_mem))))
  exact ml48Wrap_meets (hst.get (n := "ml48") (by unfold ml48StageMod; wram_module_mem))
    (ml48Conv_meets (hst.get (n := "ml48Conv") (by unfold ml48StageMod; wram_module_mem)) hone)
    (combineMainMod_meets hcm)
    (ml48Out_meets (hst.get (n := "ml48Out") (by unfold ml48StageMod; wram_module_mem)) hsl)

end MinorDecomp
