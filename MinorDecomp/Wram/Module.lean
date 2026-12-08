module

public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Wram.Components
public import MinorDecomp.Wram.ComponentsOff
public import MinorDecomp.Wram.Induced
public import MinorDecomp.Wram.SimpleShadow
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Combined word-RAM graph module

This file collects all five graph procedures and their helpers into one `Module String`
(`wramGraphMod`) so downstream algorithms can link it alongside `WordRAM.Std.arrayMod`
(which supplies `prefixSums` for `incBuild`).

Included procedures:
* `incCount`, `incFill`, `incBuild` (`MinorDecomp/Wram/Incidence.lean`)
* `compScan`, `components` (`MinorDecomp/Wram/Components.lean`)
* `compOffScan`, `compOff` (`MinorDecomp/Wram/ComponentsOff.lean`)
* `inducedSubgraph`, `growSubgraph` (`MinorDecomp/Wram/Induced.lean`)
* `shadowScan`, `simpleShadow` (`MinorDecomp/Wram/SimpleShadow.lean`)
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wram

/-- The combined module containing all graph-reading, component, subgraph, and simple-shadow
procedures. Link alongside `WordRAM.Std.arrayMod` (used by `incBuild` for `prefixSums`). -/
def wramGraphMod : Module String :=
  ⟨incMod.procs ++ compMod.procs ++ compOffMod.procs ++ inducedMod.procs ++ simpleShadowMod.procs⟩

theorem wramGraphMod_noRand : wramGraphMod.NoRand := by
  intro q hq idx
  simp only [wramGraphMod, List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · exact incMod_noRand q hq idx
  · exact compMod_noRand q hq idx
  · exact compOffMod_noRand q hq idx
  · exact inducedMod_noRand q hq idx
  · exact simpleShadowMod_noRand q hq idx

theorem wramGraphMod_placed_inc {p : Program} {idx : String → ℕ}
    (h : wramGraphMod.Placed p idx) : incMod.Placed p idx :=
  fun n b hq => h n b (by first | mem_step | simp [wramGraphMod, hq])

theorem wramGraphMod_placed_comp {p : Program} {idx : String → ℕ}
    (h : wramGraphMod.Placed p idx) : compMod.Placed p idx :=
  fun n b hq => h n b (by first | mem_step | simp [wramGraphMod, hq])

theorem wramGraphMod_placed_compOff {p : Program} {idx : String → ℕ}
    (h : wramGraphMod.Placed p idx) : compOffMod.Placed p idx :=
  fun n b hq => h n b (by first | mem_step | simp [wramGraphMod, hq])

theorem wramGraphMod_placed_induced {p : Program} {idx : String → ℕ}
    (h : wramGraphMod.Placed p idx) : inducedMod.Placed p idx :=
  fun n b hq => h n b (by first | mem_step | simp [wramGraphMod, hq])

theorem wramGraphMod_placed_simpleShadow {p : Program} {idx : String → ℕ}
    (h : wramGraphMod.Placed p idx) : simpleShadowMod.Placed p idx :=
  fun n b hq => h n b (by first | mem_step | simp [wramGraphMod, hq])

end MinorDecomp.Wram
