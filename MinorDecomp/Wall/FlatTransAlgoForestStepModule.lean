module

public import MinorDecomp.Wall.FlatTransAlgoForestStepCorrect
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linking one complete forest iteration

This file links the search-and-store iteration used by GSW
Lemma 7.1 with its verified search and storage procedures. One deterministic
module serves all graph and column parameters, with linear cost per iteration.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- One uniform module performs a complete forest extension iteration. -/
def flatForestStepMod : Module String :=
  ⟨[("flat_forest_step", fun idx => flatForestStep (idx "flat_pair_fill")
      (idx "flat_find_extension") (idx "flat_store_extension"))] ++
    flatFindExtensionMod.procs ++ flatStoreExtensionMod.procs⟩

/-- Every placing program implements the represented forest iteration in
`10000(n + m + 1)` credits for all graphs and column families. -/
theorem flatForestStepMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatForestStepMod.Placed prog idx)
    (G : Graph) (cols : ℕ) (labels : List ℕ) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ)) :
    Meets w prog (idx "flat_forest_step")
      ((flatForestStepSpec w G cols labels parts 𝒜).withCost fun _ _ =>
        10000 * (G.n + G.m + 1)) := by
  have hf : flatFindExtensionMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hs : flatStoreExtensionMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  have hd : flatDisjointPathMod.Placed prog idx := by
    intro n b hb
    exact hf n b (List.mem_append_right _ hb)
  have hpair : flatPairEscapeMod.Placed prog idx := by
    intro n b hb
    exact hd n b (List.mem_append_right _ hb)
  exact flatForestStep_meets
    (hp.get (n := "flat_forest_step")
      (b := fun idx => flatForestStep (idx "flat_pair_fill")
        (idx "flat_find_extension") (idx "flat_store_extension"))
      (by first | mem_step | simp [flatForestStepMod]))
    (flatFillBlock_meets (hpair.get (n := "flat_pair_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatPairEscapeMod])))
    (flatFindExtensionMod_meets hw hf) hs G cols labels parts 𝒜

/-- The linked iteration is deterministic and its procedure names are distinct. -/
theorem flatForestStepMod_deterministic :
    flatForestStepMod.NoRand ∧ flatForestStepMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | hs
    · rcases List.mem_append.mp hl with hm | hf
      · simp only [List.mem_singleton] at hm
        subst pair
        simp [flatForestStep, Stmt.NoRand]
      · exact flatFindExtensionMod_deterministic.1 pair hf idx
    · exact flatStoreExtensionMod_deterministic.1 pair hs idx
  · decide

end

end MinorDecomp.Wall
