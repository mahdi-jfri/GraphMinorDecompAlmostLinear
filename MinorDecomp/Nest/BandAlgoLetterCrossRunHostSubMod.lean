/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossMod
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSpecs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSkel
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoSkel
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostCycle
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPeelFar
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPeelA
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPeelR
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPeelNear
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPeelN
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPaste
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostWriteHdr
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPaste
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostEmit
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueHost
import MinorDecomp.Nest.BandAlgoLayersMain
import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import MinorDecomp.Nest.BandAlgoPasteMain
import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import MinorDecomp.Surface.PasteScan
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Sub-Module of the Crosscap Letter Program (`lcRunHostSubMod`)

Packages every procedure below the top of Stage (e) (`lcRunHost`, calls 22–24 of the crosscap
Lemma 10.7 program) that is not already provided by the fixed modules of `bandLetterCrossMod`
(`Nest/BandAlgoLetterCrossMod.lean`).

- `lcRunHostSubMod` holds the 22 Stage (e) sub-procedures and shared helpers:
  `lcRunHostReadSize`, `lcRunWriteCrossBase`, `lcRunHostSkel`, `lcRunHostDoSkel`,
  `lcRunHostTwoChordCycle`, `lcRunHostPeelFar`, `lcRunHostDoPeelA`, `lcRunHostDoPeelR`,
  `lcRunHostPeelNear`, `lcRunHostDoPeelN`, `lcRunRange`, `lhRunPasteRing`, `lcRunHostPaste`,
  `lcRunHostWriteHdr`, `lcRunHostDoPaste`, `lcRunHostCore`, `lcRunHostEmitNear`,
  `lcRunHostDoEmitNear`, `lcRunHostDoEmitOut`, `lcRunHostDoEmitRec`, `lcRunHostEmitRend`,
  and `lcRunHostDoEmitRend`.
- The remaining 14 callees (`bl.copyOff`, `bp.emitMap`, `bandBuildSkel`, `bp.pcPeriod`,
  `lb.simplePaste`, `lb.remapFlags`, `lcFlagLabels`, `lcWrite10`, `lcPeelCycle`,
  `lcPeelNearMap`, `lcCrossHostLists`, `lcCrossHostFlags`, `lcEmitFarCells`,
  `lcBuildHostRend`) live in `bandLetterCrossMod` and are referenced by name through `idxBase`.
- `lcRunHostSubMod_noRand`: determinism.
- `lcRunHostSubMod_meets_ext`: in every placement of
  `lcRunHostSubMod` agreeing on its external callees with a placement of `bandLetterCrossMod`,
  all six sub-procedures called by the Stage (e) top (`lcRunHostReadSize`, `lcRunHostCore`,
  `lcRunHostDoEmitNear`, `lcRunHostDoEmitOut`, `lcRunHostDoEmitRec`, `lcRunHostDoEmitRend`)
  meet their published specifications and explicit linear costs (`LcRunHostSubCallsMeets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Module Definition and Name Lists -/

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (e) of the crosscap Lemma 10.7 program, containing
all 22 sub-procedures and shared helpers below the top (`lcRunHost` and `lcRunHostEmitAll`)
that are not already in `bandLetterCrossMod`. -/
def lcRunHostSubMod : Module String :=
  ⟨[("lcRunHostReadSize", fun _ => lcRunHostReadSize),
    ("lcRunWriteCrossBase", fun idx => lcRunWriteCrossBase (idx "lcWrite10")),
    ("lcRunHostSkel", fun idx => lcRunHostSkel
      (idx "bl.copyOff") (idx "lcCrossHostLists")
      (idx "lcRunWriteCrossBase") (idx "bandBuildSkel")),
    ("lcRunHostDoSkel", fun idx => lcRunHostDoSkel (idx "lcRunHostSkel")),
    ("lcRunHostTwoChordCycle", fun _ => lcRunHostTwoChordCycle),
    ("lcRunHostPeelFar", fun idx => lcRunHostPeelFar
      (idx "lcRunHostTwoChordCycle") (idx "lcPeelCycle") (idx "bp.emitMap")),
    ("lcRunHostDoPeelA", fun idx => lcRunHostDoPeelA (idx "lcRunHostPeelFar")),
    ("lcRunHostDoPeelR", fun idx => lcRunHostDoPeelR (idx "lcRunHostPeelFar")),
    ("lcRunHostPeelNear", fun idx => lcRunHostPeelNear
      (idx "bl.copyOff") (idx "lcPeelNearMap") (idx "bp.emitMap")),
    ("lcRunHostDoPeelN", fun idx => lcRunHostDoPeelN (idx "lcRunHostPeelNear")),
    ("lcRunRange", fun _ => lcRunRange),
    ("lhRunPasteRing", fun idx => lhRunPasteRing
      (idx "bp.pcPeriod") (idx "lb.simplePaste") (idx "lb.remapFlags")),
    ("lcRunHostPaste", fun idx => lcRunHostPaste
      (idx "lcCrossHostFlags") (idx "lcRunRange") (idx "lhRunPasteRing")),
    ("lcRunHostWriteHdr", fun _ => lcRunHostWriteHdr),
    ("lcRunHostDoPaste", fun idx => lcRunHostDoPaste
      (idx "lcRunHostPaste") (idx "lcRunHostWriteHdr")),
    ("lcRunHostCore", fun idx => lcRunHostCore
      (idx "lcRunHostReadSize") (idx "lcRunHostDoSkel") (idx "lcRunHostDoPeelA")
      (idx "lcRunHostDoPeelR") (idx "lcRunHostDoPeelN") (idx "lcRunHostDoPaste")),
    ("lcRunHostEmitNear", fun idx => lcRunHostEmitNear
      (idx "lcFlagLabels") (idx "bl.copyOff") (idx "lcEmitFarCells")),
    ("lcRunHostDoEmitNear", fun idx => lcRunHostDoEmitNear (idx "lcRunHostEmitNear")),
    ("lcRunHostDoEmitOut", fun idx => lcRunHostDoEmitOut (idx "lcEmitFarCells")),
    ("lcRunHostDoEmitRec", fun idx => lcRunHostDoEmitRec (idx "lcEmitFarCells")),
    ("lcRunHostEmitRend", fun idx => lcRunHostEmitRend (idx "lcBuildHostRend")),
    ("lcRunHostDoEmitRend", fun idx => lcRunHostDoEmitRend (idx "lcRunHostEmitRend"))]⟩

/-- Procedure names of `lcRunHostSubMod`. -/
def lcRunHostSubModNames : List String :=
  ["lcRunHostReadSize", "lcRunWriteCrossBase", "lcRunHostSkel", "lcRunHostDoSkel",
   "lcRunHostTwoChordCycle", "lcRunHostPeelFar", "lcRunHostDoPeelA", "lcRunHostDoPeelR",
   "lcRunHostPeelNear", "lcRunHostDoPeelN", "lcRunRange", "lhRunPasteRing",
   "lcRunHostPaste", "lcRunHostWriteHdr", "lcRunHostDoPaste", "lcRunHostCore",
   "lcRunHostEmitNear", "lcRunHostDoEmitNear", "lcRunHostDoEmitOut", "lcRunHostDoEmitRec",
   "lcRunHostEmitRend", "lcRunHostDoEmitRend"]

/-- External procedure names in `bandLetterCrossMod` called by procedures in
`lcRunHostSubMod`. -/
def lcRunHostSubModExtNames : List String :=
  ["bl.copyOff", "bp.emitMap", "bandBuildSkel", "bp.pcPeriod",
   "lb.simplePaste", "lb.remapFlags", "lcFlagLabels", "lcWrite10",
   "lcPeelCycle", "lcPeelNearMap", "lcCrossHostLists", "lcCrossHostFlags",
   "lcEmitFarCells", "lcBuildHostRend"]

/-- Bundled verification of the six Stage (e) sub-procedures called by the top procedures
(`lcRunHost` and `lcRunHostEmitAll`). -/
structure LcRunHostSubCallsMeets (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  readSize : Meets w p (idx "lcRunHostReadSize")
    ((lcRunHostReadSizeSpec w).withCost fun _ _ => lcRunHostReadSizeCost)
  core : Meets w p (idx "lcRunHostCore")
    ((lcRunHostCoreSpec w).withCost fun x _ => lcRunHostCoreCost x.1 x.2.1)
  doEmitNear : Meets w p (idx "lcRunHostDoEmitNear")
    ((lcRunHostDoEmitNearSpec w).withCost fun x _ => lcRunHostDoEmitNearCost x.1 x.2.1)
  doEmitOut : Meets w p (idx "lcRunHostDoEmitOut")
    ((lcRunHostDoEmitOutSpec w).withCost fun x _ => lcRunHostDoEmitOutCost x.1 x.2.1)
  doEmitRec : Meets w p (idx "lcRunHostDoEmitRec")
    ((lcRunHostDoEmitRecSpec w).withCost fun x _ => lcRunHostDoEmitRecCost x.1 x.2.1)
  doEmitRend : Meets w p (idx "lcRunHostDoEmitRend")
    ((lcRunHostDoEmitRendSpec w).withCost fun x _ => lcRunHostDoEmitRendCost x.1 x.2.1)

end

/-! ## 2. Name Distinctness and Determinism -/

public theorem lcRunHostSubMod_noRand : lcRunHostSubMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## 3. Private Callee Helpers -/

private theorem meets_of_eq {α : Type*} {w : ℕ} {p : Program} {i j : ℕ} {S : Spec α}
    (he : i = j) (h : Meets w p j S) : Meets w p i S :=
  he ▸ h

/-- `"lb.simplePaste"` meets its spec in every placement of `bandLetterBuildMod`. -/
private theorem lcRunHostSubMod_simplePaste_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hLB : bandLetterBuildMod.Placed p idx) :
    Meets w p (idx "lb.simplePaste")
      ((lbSimplePasteSpec w).withCost fun x _ => lbSimplePasteCost x.M₁.F x.M₂.F) := by
  have hMark := pcMark_meets (w := w)
    (hLB.get (n := "lb.pcMark") (by simp [bandLetterBuildMod]; rfl))
  have hRank := pcRank_meets (w := w)
    (hLB.get (n := "lb.pcRank") (by simp [bandLetterBuildMod]; rfl))
  have hEA := pcEmitA_meets (w := w)
    (hLB.get (n := "lb.pcEmitA") (by simp [bandLetterBuildMod]; rfl))
  have hET := pcEmitT2_meets (w := w)
    (hLB.get (n := "lb.pcEmitT2") (by simp [bandLetterBuildMod]; rfl))
  have hEL := pcEmitL_meets (w := w)
    (hLB.get (n := "lb.pcEmitL") (by simp [bandLetterBuildMod]; rfl))
  have hEM := pcEmitMap_meets (w := w)
    (hLB.get (n := "lb.pcEmitMap") (by simp [bandLetterBuildMod]; rfl)) hEA hET hEL
  exact lbSimplePaste_meets (w := w)
    (hLB.get (n := "lb.simplePaste") (by simp [bandLetterBuildMod]; rfl))
    (hMark.withCost_mono fun _ _ => by wr_omega) hRank hEM

/-- For `2 ^ w ≤ 2`, the precondition of `lcRunHostCoreSpec` (`24 < 2 ^ w`) never holds. -/
private theorem lcRunHostCore_meets_of_small {w : ℕ} {p : Program} {fn : ℕ} {body : Stmt}
    (hw2 : ¬ 2 < 2 ^ w) (hproc : p.procs[fn]? = some body) :
    Meets w p fn ((lcRunHostCoreSpec w).withCost fun x _ => lcRunHostCoreCost x.1 x.2.1) := by
  refine ⟨body, hproc, fun ⟨idx, st, ptCr, ptRc, ptRf, ptSp⟩ args => ?_⟩
  refine Tri.mono_pre Tri.of_bot fun ρ => ?_
  dsimp only [Spec.withCost, lcRunHostCoreSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine iSup_le fun hp => ?_
  simp only [mul_assoc]
  rw [mul_left_comm (⌜ρ = argRegs args⌝ : Assn), Assn.pure_mul_le]
  rintro ⟨-, -, -, -, -, -, -, -, -, hw24⟩
  wr_omega

/-! ## 4. Main Verification Theorems (`lcRunHostSubMod_meets_ext`) -/

/-- **Verification of all six Stage (e) sub-procedures from external-callee agreement.**
Whenever `lcRunHostSubMod` is placed at `idx`, `bandLetterCrossMod` is placed at `idxBase`,
and `idx` agrees with `idxBase` on the 14 external callees in `lcRunHostSubModExtNames`,
all six procedures called by the Stage (e) top (`lcRunHostReadSize`, `lcRunHostCore`,
`lcRunHostDoEmitNear`, `lcRunHostDoEmitOut`, `lcRunHostDoEmitRec`, `lcRunHostDoEmitRend`)
meet their published specifications and explicit linear costs. -/
public theorem lcRunHostSubMod_meets_ext {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hpl : lcRunHostSubMod.Placed p idx)
    (hbase : bandLetterCrossMod.Placed p idxBase)
    (hA : ∀ s ∈ lcRunHostSubModExtNames, idx s = idxBase s) :
    LcRunHostSubCallsMeets w p idx := by
  -- Fixed sub-modules of `bandLetterCrossMod` placed at `idxBase`.
  have hGB := bandLetterCrossMod_sub_placed hbase (m := lcGlueBaseMod) (by first | mem_step | simp [lcFixedMods])
  have hGC := bandLetterCrossMod_sub_placed hbase (m := lcGlueChordsMod) (by first | mem_step | simp [lcFixedMods])
  have hGH := bandLetterCrossMod_sub_placed hbase (m := lcGlueHostMod) (by first | mem_step | simp [lcFixedMods])
  have hBC := bandLetterCrossMod_sub_placed hbase (m := bandCropMod) (by first | mem_step | simp [lcFixedMods])
  have hBL := bandLetterCrossMod_sub_placed hbase (m := bandLayersMod) (by first | mem_step | simp [lcFixedMods])
  have hBP := bandLetterCrossMod_sub_placed hbase (m := bandPasteMod) (by first | mem_step | simp [lcFixedMods])
  have hLB := bandLetterCrossMod_sub_placed hbase (m := bandLetterBuildMod) (by first | mem_step | simp [lcFixedMods])
  -- External callees that need no lower bound on `2 ^ w`, transported to `idx`.
  have hCopy := meets_of_eq (hA "bl.copyOff" (by decide))
    (layerCopyOff_meets (w := w) (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl)))
  have hEmitMap := meets_of_eq (hA "bp.emitMap" (by decide))
    (bandEmitEncodedMap_meets (w := w) (hBP.get (n := "bp.emitMap") (by simp [bandPasteMod]; rfl)))
  have hSkelB := meets_of_eq (hA "bandBuildSkel" (by decide))
    (bandPasteMod_skel_meets (w := w) hBP)
  have hPer := meets_of_eq (hA "bp.pcPeriod" (by decide))
    (pcPeriod_meets (w := w) (hBP.get (n := "bp.pcPeriod") (by simp [bandPasteMod]; rfl)))
  have hSP := meets_of_eq (hA "lb.simplePaste" (by decide))
    (lcRunHostSubMod_simplePaste_meets (w := w) hLB)
  have hRemap := meets_of_eq (hA "lb.remapFlags" (by decide))
    (lbRemapFlags_meets (w := w)
      (hLB.get (n := "lb.remapFlags") (by simp [bandLetterBuildMod]; rfl)))
  have hFL := meets_of_eq (hA "lcFlagLabels" (by decide))
    (lcGlueBaseMod_flagLabels_meets (w := w) hGB)
  have hW10 := meets_of_eq (hA "lcWrite10" (by decide))
    (lcGlueBaseMod_write10_meets (w := w) hGB)
  have hEF := meets_of_eq (hA "lcEmitFarCells" (by decide))
    (lcGlueHostMod_emitFarCells_meets (w := w) hGH hGB hBL)
  have hBHR := meets_of_eq (hA "lcBuildHostRend" (by decide))
    (lcGlueHostMod_buildHostRend_meets (w := w) hGH hBL)
  -- 1. `lcRunHostReadSize`
  have hReadSize := lcRunHostReadSize_meets (w := w)
    (hpl.get (n := "lcRunHostReadSize") (by simp [lcRunHostSubMod]; rfl))
  -- 2. `lcRunHostCore`
  have hCoreP := hpl.get (n := "lcRunHostCore") (by simp [lcRunHostSubMod]; rfl)
  have hCore : Meets w p (idx "lcRunHostCore")
      ((lcRunHostCoreSpec w).withCost fun x _ => lcRunHostCoreCost x.1 x.2.1) := by
    by_cases hw2 : 2 < 2 ^ w
    · have hw1 : 1 < 2 ^ w := by wr_omega
      have hLists := meets_of_eq (hA "lcCrossHostLists" (by decide))
        (lcGlueHostMod_crossHostLists_meets hw1 hGH hBC hBL)
      have hFlags := meets_of_eq (hA "lcCrossHostFlags" (by decide))
        (lcGlueHostMod_crossHostFlags_meets hw1 hGH hBC)
      have hPeelC := meets_of_eq (hA "lcPeelCycle" (by decide))
        (lcGlueChordsMod_peelCycle_meets hw2 hGC hBC)
      have hPeelN := meets_of_eq (hA "lcPeelNearMap" (by decide))
        (lcGlueChordsMod_peelNearMap_meets hw2 hGC hBC)
      have hCrossBase := lcRunWriteCrossBase_meets
        (hpl.get (n := "lcRunWriteCrossBase") (by simp [lcRunHostSubMod]; rfl)) hW10
      have hSkel := lcRunHostSkel_meets
        (hpl.get (n := "lcRunHostSkel") (by simp [lcRunHostSubMod]; rfl))
        hCopy hLists hCrossBase hSkelB
      have hDoSkel := lcRunHostDoSkel_meets
        (hpl.get (n := "lcRunHostDoSkel") (by simp [lcRunHostSubMod]; rfl)) hSkel
      have hTwoCyc := lcRunHostTwoChordCycle_meets (w := w)
        (hpl.get (n := "lcRunHostTwoChordCycle") (by simp [lcRunHostSubMod]; rfl))
      have hPeelFar := lcRunHostPeelFar_meets
        (hpl.get (n := "lcRunHostPeelFar") (by simp [lcRunHostSubMod]; rfl))
        hTwoCyc hPeelC hEmitMap
      have hDoPeelA := lcRunHostDoPeelA_meets
        (hpl.get (n := "lcRunHostDoPeelA") (by simp [lcRunHostSubMod]; rfl)) hPeelFar
      have hDoPeelR := lcRunHostDoPeelR_meets
        (hpl.get (n := "lcRunHostDoPeelR") (by simp [lcRunHostSubMod]; rfl)) hPeelFar
      have hPeelNear := lcRunHostPeelNear_meets
        (hpl.get (n := "lcRunHostPeelNear") (by simp [lcRunHostSubMod]; rfl))
        hCopy hPeelN hEmitMap
      have hDoPeelN := lcRunHostDoPeelN_meets
        (hpl.get (n := "lcRunHostDoPeelN") (by simp [lcRunHostSubMod]; rfl)) hPeelNear
      have hRange := lcRunRange_meets (w := w)
        (hpl.get (n := "lcRunRange") (by simp [lcRunHostSubMod]; rfl))
      have hPasteRing := lhRunPasteRing_meets
        (hpl.get (n := "lhRunPasteRing") (by simp [lcRunHostSubMod]; rfl))
        hPer hSP hRemap
      have hPaste := lcRunHostPaste_meets
        (hpl.get (n := "lcRunHostPaste") (by simp [lcRunHostSubMod]; rfl))
        hFlags hRange hPasteRing
      have hWriteHdr := lcRunHostWriteHdr_meets (w := w)
        (hpl.get (n := "lcRunHostWriteHdr") (by simp [lcRunHostSubMod]; rfl))
      have hDoPaste := lcRunHostDoPaste_meets
        (hpl.get (n := "lcRunHostDoPaste") (by simp [lcRunHostSubMod]; rfl))
        hPaste hWriteHdr
      exact lcRunHostCore_meets hCoreP hReadSize hDoSkel hDoPeelA hDoPeelR hDoPeelN hDoPaste
    · exact lcRunHostCore_meets_of_small hw2 hCoreP
  -- 3. `lcRunHostDoEmitNear`
  have hEmitNear := lcRunHostEmitNear_meets
    (hpl.get (n := "lcRunHostEmitNear") (by simp [lcRunHostSubMod]; rfl)) hFL hCopy hEF
  have hDoEmitNear := lcRunHostDoEmitNear_meets
    (hpl.get (n := "lcRunHostDoEmitNear") (by simp [lcRunHostSubMod]; rfl)) hEmitNear
  -- 4. `lcRunHostDoEmitOut`
  have hDoEmitOut := lcRunHostDoEmitOut_meets
    (hpl.get (n := "lcRunHostDoEmitOut") (by simp [lcRunHostSubMod]; rfl)) hEF
  -- 5. `lcRunHostDoEmitRec`
  have hDoEmitRec := lcRunHostDoEmitRec_meets
    (hpl.get (n := "lcRunHostDoEmitRec") (by simp [lcRunHostSubMod]; rfl)) hEF
  -- 6. `lcRunHostDoEmitRend`
  have hEmitRend := lcRunHostEmitRend_meets
    (hpl.get (n := "lcRunHostEmitRend") (by simp [lcRunHostSubMod]; rfl)) hBHR
  have hDoEmitRend := lcRunHostDoEmitRend_meets
    (hpl.get (n := "lcRunHostDoEmitRend") (by simp [lcRunHostSubMod]; rfl)) hEmitRend
  exact ⟨hReadSize, hCore, hDoEmitNear, hDoEmitOut, hDoEmitRec, hDoEmitRend⟩

end MinorDecomp
