/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereTop
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSubMod
public import MinorDecomp.Nest.L107ChildCylCoreSpec
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Closed Stage (d) Module of the Crosscap Letter Program (`lcRunSphereMod`)

Assembles the closed deterministic Word-RAM stage module `lcRunSphereMod` for Stage (d) of the
crosscap Lemma 10.7 program (`letterCrossSphereDet`, calls 18–21), linking the top procedures
(`lcRunSphereTopMod`: `"lcRunSphereTopInit"`, `"lcRunSphereEndPtr"`, `"lcRunSphereBody"`,
`"lcRunSphere"`) with `lcRunSphereSubMod` (`BandAlgoLetterCrossRunSphereSubMod.lean`).

All 20 external callees in `lcRunSphereSubModExtNames` live in `bandLetterCrossMod` and are
resolved via the `idxBase` agreement hypothesis of `bandLetterCrossMod_closed`
(`Nest/Lemma107ContractClose.lean`).

- `lcRunSphereMod_names`, `lcRunSphereMod_names_nodup`, `lcRunSphereMod_noRand`: the procedure
  names, their distinctness, and determinism.
- `lcRunSphereMod_meets` and `lcRunSphereMod_stageD_meets`: in every placement of
  `lcRunSphereMod` agreeing outside `lcRunSphereMod.names` with a placement of
  `bandLetterCrossMod`, `"lcRunSphere"` meets
  `(lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Top Sub-Module and Closed Stage (d) Module -/

@[expose] public section

/-- Top-level procedures of Stage (d) of the crosscap Lemma 10.7 program:
`lcRunSphereTopInit`, `lcRunSphereEndPtr`, `lcRunSphereBody`, and `lcRunSphere`. -/
def lcRunSphereTopMod : Module String :=
  ⟨[("lcRunSphereTopInit", fun _ => lcRunSphereTopInit),
    ("lcRunSphereEndPtr", fun _ => lcRunSphereEndPtr),
    ("lcRunSphereBody", fun idx => lcRunSphereBody
      (idx "lcRunSphereEndPtr") (idx "lcRunSpherePrep") (idx "lcRunSphereChords")
      (idx "lcRunSphereMap") (idx "lcRunSphereLevels") (idx "lcRunSphereWriteDesc")),
    ("lcRunSphere", fun idx => lcRunSphere
      (idx "lcRunSphereTopInit") (idx "lcRunSphereBody"))]⟩

/-- Closed deterministic Word-RAM module for Stage (d) (`lcRunSphere`) of the crosscap Lemma 10.7
program: links `lcRunSphereTopMod` with `lcRunSphereSubMod` (29 procedures total; all external
callees live in `bandLetterCrossMod`). -/
def lcRunSphereMod : Module String :=
  ⟨linkProcs [lcRunSphereTopMod, lcRunSphereSubMod]⟩

end

/-! ## 2. Name Distinctness, Determinism, and Stage Verification -/

private theorem lcRunSphereMod_placed_top {p : Program} {idx : String → ℕ}
    (hpl : lcRunSphereMod.Placed p idx) : lcRunSphereTopMod.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨lcRunSphereTopMod, by simp, hq⟩)

private theorem lcRunSphereMod_placed_sub {p : Program} {idx : String → ℕ}
    (hpl : lcRunSphereMod.Placed p idx) : lcRunSphereSubMod.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨lcRunSphereSubMod, by simp, hq⟩)

public section

theorem lcRunSphereMod_names :
    lcRunSphereMod.names =
      ["lcRunSphereTopInit", "lcRunSphereEndPtr", "lcRunSphereBody", "lcRunSphere"] ++
        lcRunSphereSubModNames := rfl

theorem lcRunSphereMod_names_nodup : lcRunSphereMod.names.Nodup := by
  rw [lcRunSphereMod_names]; fast_names_nodup

theorem lcRunSphereMod_noRand : lcRunSphereMod.NoRand := by
  intro q hq idx
  simp only [lcRunSphereMod, linkProcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ⟨m, rfl | rfl, hqm⟩
  · exact Module.noRand_of_check (m := lcRunSphereTopMod) (fun _ => rfl) q hqm idx
  · exact lcRunSphereSubMod_noRand q hqm idx

/-- **Closed verification of `lcRunSphereMod` against `lcRunMainSphereSpec`:**
in every placement `idx` of `lcRunSphereMod` agreeing outside `lcRunSphereMod.names` with a
placement `idxBase` of `bandLetterCrossMod`, `"lcRunSphere"` meets
`(lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1`. -/
theorem lcRunSphereMod_meets {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hpl : lcRunSphereMod.Placed p idx)
    (hbase : bandLetterCrossMod.Placed p idxBase)
    (hA : ∀ s, s ∉ lcRunSphereMod.names → s ≠ "lcRunSphere" → idx s = idxBase s) :
    Meets w p (idx "lcRunSphere")
      ((lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1) := by
  have hTop := lcRunSphereMod_placed_top hpl
  have hSub := lcRunSphereMod_placed_sub hpl
  have hSubCalls : LcRunSphereSubCallsMeets w p idx :=
    lcRunSphereSubMod_meets_ext hSub hbase fun s hs =>
      hA s
        (by rw [lcRunSphereMod_names]; revert s hs; decide)
        (by revert s hs; decide)
  have hInit := lcRunSphereTopInit_meets (w := w)
    (hTop.get (n := "lcRunSphereTopInit") (by simp [lcRunSphereTopMod]; rfl))
  have hEndPtr := lcRunSphereEndPtr_meets (w := w)
    (hTop.get (n := "lcRunSphereEndPtr") (by simp [lcRunSphereTopMod]; rfl))
  exact lcRunSphere_meets_main
    (hTop.get (n := "lcRunSphere") (by simp [lcRunSphereTopMod]; rfl))
    (hTop.get (n := "lcRunSphereBody") (by simp [lcRunSphereTopMod]; rfl))
    hInit hEndPtr hSubCalls.prep hSubCalls.chords hSubCalls.map hSubCalls.levels
    hSubCalls.writeDesc

/-- Stage-module interface matching the Stage (d) hypothesis of `bandLetterCrossMod_closed`
(`Nest/Lemma107ContractClose.lean`). -/
theorem lcRunSphereMod_stageD_meets (w : ℕ) (p : Program) (idx idxBase : String → ℕ)
    (hpl : lcRunSphereMod.Placed p idx)
    (hbase : bandLetterCrossMod.Placed p idxBase)
    (hA : ∀ s, s ∉ lcRunSphereMod.names → s ≠ "lcRunSphere" → idx s = idxBase s)
    (_hCore : Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w)) :
    Meets w p (idx "lcRunSphere")
      ((lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1) :=
  lcRunSphereMod_meets hpl hbase hA

end

end MinorDecomp
