module

public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Wall.Lemma131ModuleMain
import MinorDecomp.Wall.L131CylModule
import MinorDecomp.Society.DiskAlgo
import MinorDecomp.Lean.TubrAlgoLeanContract
import MinorDecomp.Wram.FastArithHook

/-!
# Unconditional Proof of `Lemma131Contract` (Lemma 13.1)

Assembles the full deterministic Word-RAM contract `Lemma131Contract` for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), combining:

- `lemma131Contract_of` (`MinorDecomp/Wall/Lemma131ModuleMain.lean`),
- `diskContract_of_leanContract leanContract` (`MinorDecomp/Society/DiskAlgo.lean`,
  `MinorDecomp/Lean/TubrAlgoLeanContract.lean`), and
- `l131CylMod` / `l131CylMod_meets` (`MinorDecomp/Wall/L131CylModule.lean`).
-/

namespace MinorDecomp.Wall

/-- **Lemma 13.1** (`lem:wall-state`, Section 13), full unconditional Word-RAM
contract: there exist explicit computable bounds and one deterministic linkable `Module String`
meeting `lemma131Spec` and `wallHeightSpec`. -/
public theorem lemma131Contract : Lemma131Contract :=
  lemma131Contract_of (diskContract_of_leanContract leanContract)
    ⟨l131CylMod, "l131Cyl", l131CylMod_noRand, l131CylMod_names_nodup, by rw [l131CylMod_names]; decide,
      fun _ _ _ h => l131CylMod_meets h⟩

end MinorDecomp.Wall
