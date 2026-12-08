module

public import MinorDecomp.Wall.FlatTransAlgoForestLoopCorrect
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linking the repeated Gallai forest search

One deterministic module repeats the verified forest iteration and computes
its final cut mask. Its linear-time coefficient is an explicit computable
function of `q`. The no-family-linkage condition is stated in the low-level
specification and must be supplied by the cylinder application.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- One uniform module extends a represented forest until its cut is ready. -/
def flatForestLoopMod : Module String :=
  ⟨[("flat_forest_loop", fun idx => flatForestLoop (idx "flat_forest_step")
      (idx "flat_pair_fill") (idx "flat_prepare_cut_mask"))] ++
    flatForestStepMod.procs ++ flatCutMaskMod.procs⟩

/-- Every placing program implements the negative-linkage forest loop within
`20000(4q + 1)(n + m + 1)` credits, for all graph and column parameters. -/
theorem flatForestLoopMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatForestLoopMod.Placed prog idx)
    (G : Graph) (cols q : ℕ) (labels : List ℕ) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ)) :
    Meets w prog (idx "flat_forest_loop")
      ((flatForestLoopSpec w G cols q labels parts 𝒜).withCost fun _ _ =>
        20000 * (4 * q + 1) * (G.n + G.m + 1)) := by
  have hs : flatForestStepMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hc : flatCutMaskMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  have hf : flatFindExtensionMod.Placed prog idx := by
    intro n b hb
    exact hs n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hd : flatDisjointPathMod.Placed prog idx := by
    intro n b hb
    exact hf n b (List.mem_append_right _ hb)
  have hpair : flatPairEscapeMod.Placed prog idx := by
    intro n b hb
    exact hd n b (List.mem_append_right _ hb)
  exact flatForestLoop_meets
    (hp.get (n := "flat_forest_loop")
      (b := fun idx => flatForestLoop (idx "flat_forest_step")
        (idx "flat_pair_fill") (idx "flat_prepare_cut_mask"))
      (by first | mem_step | simp [flatForestLoopMod])) G cols q labels parts 𝒜
    (flatForestStepMod_meets hw hs G cols labels parts 𝒜)
    (flatFillBlock_meets (hpair.get (n := "flat_pair_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatPairEscapeMod])))
    (flatCutMaskMod_meets hc)

/-- The linked forest loop has no random instructions and distinct procedure names. -/
theorem flatForestLoopMod_deterministic :
    flatForestLoopMod.NoRand ∧ flatForestLoopMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | hc
    · rcases List.mem_append.mp hl with hm | hs
      · simp only [List.mem_singleton] at hm
        subst pair
        simp [flatForestLoop, Stmt.NoRand]
      · exact flatForestStepMod_deterministic.1 pair hs idx
    · exact flatCutMaskMod_deterministic.1 pair hc idx
  · decide

end

end MinorDecomp.Wall
