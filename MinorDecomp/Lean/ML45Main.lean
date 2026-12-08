module

public import MinorDecomp.Lean.ML45Wrap
public import MinorDecomp.Lean.TangleUnbrAlgoMainMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.5 as a module

This file proves the contract `MainLemma45` of `MainLemmaSpecs.lean`: one module, for all `k`
and `s ≥ k`, whose entry `"ml45"` meets the stage spec `ml45Spec` with the constant `200`. So the
time is `(s+1)^{200(k+1)} (‖G‖ + 1)`, which is the bound `s^{O(k)} ‖G‖` of the paper, and the output
store uses at most that many new entries of each array.

The module links the modules of `tangleUnbrMain` (`main_lemma_4_5_modules`,
`TangleUnbrAlgoMainMod.lean`) with the wrapper `ml45Wrap` (`ML45Wrap.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-- The procedure of the stage: the wrapper. -/
def ml45WrapMod : Module String :=
  ⟨[("ml45", fun idx => ml45Wrap (idx "tangleUnbrMain"))]⟩

/-- The modules that Main Lemma 4.5 uses. -/
def ml45Mods : List (Module String) := main_lemma_4_5_modules ++ [ml45WrapMod]

/-- **The module of Main Lemma 4.5.** Its entry is `"ml45"`. -/
def ml45Module : Module String := ⟨linkProcs ml45Mods⟩

theorem ml45WrapMod_noRand : ml45WrapMod.NoRand := by
  unfold ml45WrapMod; wram_no_rand

theorem ml45Module_noRand : ml45Module.NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  simp only [ml45Mods, main_lemma_4_5_modules, lemma_11_4_modules, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  have h : m.NoRand := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold arrayMod; wram_no_rand
    · unfold stackMod; wram_no_rand
    · exact Wram.incMod_noRand
    · exact Wram.compMod_noRand
    · exact Flow.flowMod_noRand
    · exact hgOpsMod_noRand
    · exact connChipSeedMod_noRand
    · exact connChipDecompMod_noRand
    · exact sbdReplaceMod_noRand
    · exact tangleUnbrMainMod_noRand
    · exact ml45WrapMod_noRand
  exact h q hqm idx

set_option maxRecDepth 20000 in
theorem ml45Module_names_nodup : ml45Module.names.Nodup := by
  fast_names_nodup

set_option maxRecDepth 20000 in
theorem ml45_mem_names : "ml45" ∈ ml45Module.names := by
  fast_names_mem

/-- **Main Lemma 4.5** (`the:highlevel:makektangleunbreakable`) as a
module, with the constant `200`. -/
theorem mainLemma45 : MainLemma45 := by
  refine ⟨200, ml45Module, "ml45", ml45Module_noRand, ml45Module_names_nodup, ml45_mem_names,
    ?_⟩
  intro w p idx hP
  have hpl : ∀ m ∈ ml45Mods, m.Placed p idx :=
    fun m hm n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have mem : ∀ m ∈ main_lemma_4_5_modules, m ∈ ml45Mods :=
    fun m hm => List.mem_append_left _ hm
  have hwr := hpl ml45WrapMod (by first | mem_step | simp [ml45Mods])
  exact ml45Wrap_meets (hwr.get (n := "ml45") (by unfold ml45WrapMod; wram_module_mem))
    (fun hw => tangleUnbrMainMod_meets hw
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules, lemma_11_4_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules])))
      (hpl _ (mem _ (by first | mem_step | simp [main_lemma_4_5_modules]))))

end MinorDecomp
