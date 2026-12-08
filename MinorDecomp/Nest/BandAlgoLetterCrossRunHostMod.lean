/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostTop
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSubMod
public import MinorDecomp.Nest.L107ChildCylCoreSpec
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Closed Stage (e) Module of the Crosscap Letter Program (`lcRunHostMod`)

Assembles the closed deterministic Word-RAM stage module `lcRunHostMod` for Stage (e) of the
crosscap Lemma 10.7 program (`letterCrossHostDet`, calls 22–24), linking the top procedures
(`lcRunHostTopMod`: `"lcRunHostEmitAll"`, `"lcRunHost"`) with `lcRunHostSubMod`
(`BandAlgoLetterCrossRunHostSubMod.lean`).

All 14 external callees in `lcRunHostSubModExtNames` live in `bandLetterCrossMod` and are
resolved via the `idxBase` agreement hypothesis of `bandLetterCrossMod_closed`
(`Nest/Lemma107ContractClose.lean`).

- `lcRunHostMod_names`, `lcRunHostMod_names_nodup`, `lcRunHostMod_noRand`: distinct procedure
  names and determinism.
- `lcRunHostMod_meets` and `lcRunHostMod_stageE_meets`: in every placement of `lcRunHostMod`
  agreeing outside `lcRunHostMod.names` with a placement of `bandLetterCrossMod`,
  `"lcRunHost"` meets `(lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Top Sub-Module and Closed Stage (e) Module -/

@[expose] public section

/-- Top-level procedures of Stage (e) of the crosscap Lemma 10.7 program:
`lcRunHostEmitAll` and `lcRunHost`. -/
def lcRunHostTopMod : Module String :=
  ⟨[("lcRunHostEmitAll", fun idx => lcRunHostEmitAll
      (idx "lcRunHostDoEmitNear") (idx "lcRunHostDoEmitOut")
      (idx "lcRunHostDoEmitRec") (idx "lcRunHostDoEmitRend")),
    ("lcRunHost", fun idx => lcRunHost
      (idx "lcRunHostReadSize") (idx "lcRunHostCore") (idx "lcRunHostEmitAll"))]⟩

/-- Closed deterministic Word-RAM module for Stage (e) (`lcRunHost`) of the crosscap Lemma 10.7
program: links `lcRunHostTopMod` with `lcRunHostSubMod` (24 procedures total; all external
callees live in `bandLetterCrossMod`). -/
def lcRunHostMod : Module String :=
  ⟨linkProcs [lcRunHostTopMod, lcRunHostSubMod]⟩

end

/-! ## 2. Name Distinctness, Determinism, and Stage Verification -/

private theorem lcRunHostMod_placed_top {p : Program} {idx : String → ℕ}
    (hpl : lcRunHostMod.Placed p idx) : lcRunHostTopMod.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨lcRunHostTopMod, by simp, hq⟩)

private theorem lcRunHostMod_placed_sub {p : Program} {idx : String → ℕ}
    (hpl : lcRunHostMod.Placed p idx) : lcRunHostSubMod.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨lcRunHostSubMod, by simp, hq⟩)

public section

theorem lcRunHostMod_names :
    lcRunHostMod.names = ["lcRunHostEmitAll", "lcRunHost"] ++ lcRunHostSubModNames := rfl

theorem lcRunHostMod_names_nodup : lcRunHostMod.names.Nodup := by
  rw [lcRunHostMod_names]; fast_names_nodup

theorem lcRunHostMod_noRand : lcRunHostMod.NoRand := by
  intro q hq idx
  simp only [lcRunHostMod, linkProcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ⟨m, rfl | rfl, hqm⟩
  · exact Module.noRand_of_check (m := lcRunHostTopMod) (fun _ => rfl) q hqm idx
  · exact lcRunHostSubMod_noRand q hqm idx

/-- **Closed verification of `lcRunHostMod` against `lcRunMainHostSpec`:**
in every placement `idx` of `lcRunHostMod` agreeing outside `lcRunHostMod.names` with a
placement `idxBase` of `bandLetterCrossMod`, `"lcRunHost"` meets
`(lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1`. -/
theorem lcRunHostMod_meets {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hpl : lcRunHostMod.Placed p idx)
    (hbase : bandLetterCrossMod.Placed p idxBase)
    (hA : ∀ s, s ∉ lcRunHostMod.names → s ≠ "lcRunHost" → idx s = idxBase s) :
    Meets w p (idx "lcRunHost")
      ((lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1) := by
  have hTop := lcRunHostMod_placed_top hpl
  have hSub := lcRunHostMod_placed_sub hpl
  have hSubCalls : LcRunHostSubCallsMeets w p idx :=
    lcRunHostSubMod_meets_ext hSub hbase fun s hs =>
      hA s
        (by rw [lcRunHostMod_names]; revert s hs; decide)
        (by revert s hs; decide)
  have hEmitAll := lcRunHostEmitAll_meets
    (hTop.get (n := "lcRunHostEmitAll") (by simp [lcRunHostTopMod]; rfl))
    hSubCalls.doEmitNear hSubCalls.doEmitOut hSubCalls.doEmitRec hSubCalls.doEmitRend
  exact lcRunHost_meets_main
    (hTop.get (n := "lcRunHost") (by simp [lcRunHostTopMod]; rfl))
    hSubCalls.readSize hSubCalls.core hEmitAll

/-- Stage-module interface matching the Stage (e) hypothesis of `bandLetterCrossMod_closed`
(`Nest/Lemma107ContractClose.lean`). -/
theorem lcRunHostMod_stageE_meets (w : ℕ) (p : Program) (idx idxBase : String → ℕ)
    (hpl : lcRunHostMod.Placed p idx)
    (hbase : bandLetterCrossMod.Placed p idxBase)
    (hA : ∀ s, s ∉ lcRunHostMod.names → s ≠ "lcRunHost" → idx s = idxBase s)
    (_hCore : Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w)) :
    Meets w p (idx "lcRunHost")
      ((lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1) :=
  lcRunHostMod_meets hpl hbase hA

end

end MinorDecomp
