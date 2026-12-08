/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereNeeds
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSubMod
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTop
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereWrap
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Module of the Handle Letter Program (`lhRunSphereMod`)

The handle letter program is closed by `bandLetterHandleMod_closed`
(`Nest/Lemma107ContractClose.lean`) from three stage modules. This file gives the module of
Stage (d), in the form that theorem asks for: a module `lhRunSphereMod` with entry
`"lhRunSphere"`, no randomness, distinct names, and, in every placement, the entry meets
`lhRunMainSphereSpec`.

The module holds the entry `lhRunSphere`, its second half `lhRunSphereBack`, and the 55
procedures of `lhRunSphereSubMod`. The other callees are procedures of `bandLetterHandleMod`,
which a stage module calls by name.

- `lhRunSphereMod_stage_meets`: in every placement, the entry meets `lhRunMainSphereSpec`. This
  is the Stage (d) hypothesis `hDM` of `bandLetterHandleMod_closed`. The pure facts that the
  steps of stage (d) need come from `lhRunSphereNeedsOfPre_holds`
  (`Nest/BandAlgoLetterHandleRunSphereNeeds.lean`). The theorem has no hypothesis.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The Stage (d) module of the handle letter program: the entry `lhRunSphere`, its second half
`lhRunSphereBack`, and the procedures of `lhRunSphereSubMod`. -/
def lhRunSphereMod : Module String :=
  ⟨[("lhRunSphere", fun idx => lhRunSphere
      (idx "lhRunBuildChordPieces") (idx "lhRunSphereSkelPaste") (idx "lhRunSphereUnpack")
      (idx "lhRunSphPackSrcs") (idx "lhRunSphereBack")),
    ("lhRunSphereBack", fun idx => lhRunSphereBack
      (idx "lhRunSphereCells") (idx "lhRunSphPackLvlIn") (idx "lhRunSphereLevels")
      (idx "lhRunSphereWriteDesc"))] ++ lhRunSphereSubMod.procs⟩

/-- Procedure names of `lhRunSphereMod`. -/
def lhRunSphereModNames : List String :=
  "lhRunSphere" :: "lhRunSphereBack" :: lhRunSphereSubModNames

end

public theorem lhRunSphereMod_names : lhRunSphereMod.names = lhRunSphereModNames := rfl

public theorem lhRunSphereMod_names_nodup : lhRunSphereMod.names.Nodup := by
  rw [lhRunSphereMod_names]; fast_names_nodup

public theorem lhRunSphereMod_noRand : lhRunSphereMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- The sub-module is placed whenever the module is. -/
public theorem lhRunSphereMod_sub_placed {p : Program} {idx : String → ℕ}
    (hpl : lhRunSphereMod.Placed p idx) : lhRunSphereSubMod.Placed p idx :=
  fun n b hq => hpl n b (List.mem_append_right _ hq)

/-- **Stage (d) module of the handle letter program.** In every placement `idx` of
`lhRunSphereMod` that agrees, outside its names, with a placement `idxBase` of
`bandLetterHandleMod`, the entry `"lhRunSphere"` meets `lhRunMainSphereSpec` with time
`lhRunSphereCost`. This is the Stage (d) hypothesis `hDM` of `bandLetterHandleMod_closed`, for
`mD := lhRunSphereMod` and `eD := "lhRunSphere"`.

The eight calls of the entry meet their specs by `lhRunSphereSubMod_meets_ext`, which needs the
agreement only on the callees outside the module. Then the entry meets its stage spec
(`lhRunSphere_meets`) and the run's spec (`lhRunSphere_meets_main`, with the pure facts of
`lhRunSphereNeedsOfPre_holds`). The hypothesis on `"l107ChildCylCore"` is not used: Stage (d)
does not call it. -/
public theorem lhRunSphereMod_stage_meets :
    ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      lhRunSphereMod.Placed p idx → bandLetterHandleMod.Placed p idxBase →
      (∀ s, s ∉ lhRunSphereMod.names → s ≠ "lhRunSphere" → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx "lhRunSphere")
        ((lhRunMainSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1) := by
  intro w p idx idxBase hpl hbase hagree _
  have hA : ∀ s ∈ lhRunSphereSubModExtNames, idx s = idxBase s := fun s hs =>
    hagree s (by rw [lhRunSphereMod_names]; revert s; decide)
      (by rintro rfl; revert hs; decide)
  have hcalls := lhRunSphereSubMod_meets_ext (w := w) (lhRunSphereMod_sub_placed hpl) hbase hA
  exact lhRunSphere_meets_main lhRunSphereNeedsOfPre_holds
    (lhRunSphere_meets (hpl.get (n := "lhRunSphere") (by simp [lhRunSphereMod]; left; rfl))
      (hpl.get (n := "lhRunSphereBack") (by simp [lhRunSphereMod]; left; rfl))
      hcalls.buildChordPieces hcalls.skelPaste hcalls.unpack hcalls.packSrcs hcalls.cells
      hcalls.packLvlIn hcalls.levels hcalls.writeDesc)

end MinorDecomp
