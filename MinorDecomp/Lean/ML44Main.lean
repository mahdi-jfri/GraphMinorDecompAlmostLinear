module

public import MinorDecomp.Lean.ML44Wrap
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.4 as a module

This file proves the contract `MainLemma44 dwBound` of `MainLemmaSpecs.lean`: one module, for
all `k`, whose entry `"ml44"` meets the stage spec `ml44Spec` with the constant `300`. So the
output torsos are `(2^{300(k+1)}, k)`-unbreakable and the time is `2^{300(k+1)^2} (‖G‖ + 1)`,
which are the bounds `2^{O(k)}` and `2^{O(k²)} ‖G‖` of the paper.

The module links the modules that `upMain` uses (`upMain_linked`, `ML44Mod.lean`) with the two
procedures of the stage: the layout `ml44Lay` and the wrapper `ml44Wrap` (`ML44Wrap.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-- The two procedures of the stage: the layout of the work areas and the wrapper. -/
def ml44WrapMod : Module String :=
  ⟨[("ml44Lay", fun idx => ml44Lay (idx "lcPow") (idx "connChipChoose")),
    ("ml44", fun idx => ml44Wrap (idx "ml44Lay") (idx "upMain"))]⟩

/-- The modules that Main Lemma 4.4 uses. -/
def ml44Mods : List (Module String) :=
  [arrayMod, stackMod, Wram.wramGraphMod, Flow.flowMod, hgOpsMod, connChipSeedMod,
    connChipDecompMod, upMod, ml44WrapMod]

/-- **The module of Main Lemma 4.4.** Its entry is `"ml44"`. -/
def ml44Module : Module String := ⟨linkProcs ml44Mods⟩

theorem ml44WrapMod_noRand : ml44WrapMod.NoRand := by
  unfold ml44WrapMod; wram_no_rand

theorem ml44Module_noRand : ml44Module.NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  simp only [ml44Mods, List.mem_cons, List.not_mem_nil, or_false] at hm
  have h : m.NoRand := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold arrayMod; wram_no_rand
    · unfold stackMod; wram_no_rand
    · exact Wram.wramGraphMod_noRand
    · exact Flow.flowMod_noRand
    · exact hgOpsMod_noRand
    · exact connChipSeedMod_noRand
    · exact connChipDecompMod_noRand
    · exact upMod_noRand
    · exact ml44WrapMod_noRand
  exact h q hqm idx

set_option maxRecDepth 20000 in
theorem ml44Module_names_nodup : ml44Module.names.Nodup := by
  fast_names_nodup

set_option maxRecDepth 20000 in
theorem ml44_mem_names : "ml44" ∈ ml44Module.names := by
  fast_names_mem

/-- **Main Lemma 4.4** (`the:highlevel:upwlalgo`) as a module, for the
input of Main Lemma 4.3, with the constant `300`. -/
theorem mainLemma44 : MainLemma44 dwBound := by
  refine ⟨300, ml44Module, "ml44", ml44Module_noRand, ml44Module_names_nodup, ml44_mem_names,
    ?_⟩
  intro w p idx hP
  have hpl : ∀ m ∈ ml44Mods, m.Placed p idx :=
    fun m hm n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have harr := hpl arrayMod (by first | mem_step | simp [ml44Mods])
  have hstk := hpl stackMod (by first | mem_step | simp [ml44Mods])
  have hg := hpl Wram.wramGraphMod (by first | mem_step | simp [ml44Mods])
  have hfl := hpl Flow.flowMod (by first | mem_step | simp [ml44Mods])
  have hhg := hpl hgOpsMod (by first | mem_step | simp [ml44Mods])
  have hseed := hpl connChipSeedMod (by first | mem_step | simp [ml44Mods])
  have hdec := hpl connChipDecompMod (by first | mem_step | simp [ml44Mods])
  have hup := hpl upMod (by first | mem_step | simp [ml44Mods])
  have hwr := hpl ml44WrapMod (by first | mem_step | simp [ml44Mods])
  have hlay := ml44Lay_meets (w := w)
    (hwr.get (n := "ml44Lay") (by unfold ml44WrapMod; wram_module_mem))
    (lcPow_meets (hseed.get (n := "lcPow") (by unfold connChipSeedMod; wram_module_mem)))
    (connChipChoose_meets
      (hdec.get (n := "connChipChoose") (by unfold connChipDecompMod; wram_module_mem)))
  exact ml44Wrap_meets (hwr.get (n := "ml44") (by unfold ml44WrapMod; wram_module_mem)) hlay
    (fun hw => upMain_linked hw harr hstk hg hfl hhg hseed hdec hup)

end MinorDecomp
