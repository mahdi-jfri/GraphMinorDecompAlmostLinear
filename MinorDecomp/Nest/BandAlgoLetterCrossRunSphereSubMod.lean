/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossMod
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSpecs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSpherePrep
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChords
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereMap
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlCut
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlSegs
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlTrace
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLevels
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereDesc
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
import MinorDecomp.Nest.BandAlgoCropMain
import MinorDecomp.Nest.BandAlgoCropProcs
import MinorDecomp.Nest.BandAlgoLayersMain
import MinorDecomp.Nest.BandAlgoPasteMain
import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import MinorDecomp.Nest.BandAlgoGlueChordsArc
import MinorDecomp.Surface.PasteScan
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Sub-Module of the Crosscap Letter Program (`lcRunSphereSubMod`)

Packages every procedure below the top entry `lcRunSphere` of Stage (d) (calls 18–21 of the
crosscap Lemma 10.7 program) that is not already provided by the fixed modules of
`bandLetterCrossMod` (`Nest/BandAlgoLetterCrossMod.lean`).

- `lcRunSphereSubMod` holds the 25 Stage (d) sub-procedures and helpers:
  `lcRunReadStageSize`, `lcRunRailOffs`, `lcRunSpherePrep`, `lcRunSphereChordsCopy`,
  `lcRunSphereChordsDescA`, `lcRunSphereChordsDescB`, `lcRunSphereChords`,
  `lcRunWriteRing4Base`, `lcRunSphereSkel`, `lhRunPasteRing`, `lcRunSpherePaste`,
  `lcRunSphereCellsStepA`, `lcRunSphereCellsStepR`, `lcRunSphereCells`, `lcRunSphereMap`,
  `lcRunSphereLvlCut`, `lcRunMidPath`, `lcRunSphereLvlSegsA`, `lcRunSphereLvlSegsB`,
  `lcRunSphereLvlSegs`, `lcRunSphereLvlTrace`, `lcRunSphereLevels`,
  `lcRunSphereWriteDescA`, `lcRunSphereWriteDescB`, and `lcRunSphereWriteDesc`.
- The remaining 20 callees (`lcSetSlice`, `lcNodeMask`, `lcEdgeCellTab`, `lcWrite10`,
  `lcUnpackMap`, `lcBuildChordPieces`, `lcPieceCells`, `lcCopyRevSlice`,
  `lcCycleArcAvoidingProc`, `bc.lastInMask`, `bandGlueCycle`, `bandTraceCycle`,
  `bandSideMasks`, `bp.copy`, `bp.zero`, `bandBuildSkel`, `bp.emitMap`, `bp.pcPeriod`,
  `lb.simplePaste`, `lb.remapFlags`) live in `bandLetterCrossMod` and are referenced by name
  through `idxBase`.
- `lcRunSphereSubMod_noRand`: determinism.
- `lcRunSphereSubMod_meets_ext`: in every placement of
  `lcRunSphereSubMod` agreeing on its external callees with a placement of `bandLetterCrossMod`,
  all six sub-procedures called by the Stage (d) top (`lcRunReadStageSize`, `lcRunSpherePrep`,
  `lcRunSphereChords`, `lcRunSphereMap`, `lcRunSphereLevels`, `lcRunSphereWriteDesc`) meet their
  published specifications and explicit linear costs (`LcRunSphereSubCallsMeets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Module Definition and Name Lists -/

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (d) of the crosscap Lemma 10.7 program, containing
all 25 sub-procedures and helpers below the top entry `lcRunSphere` that are not already in
`bandLetterCrossMod`. -/
def lcRunSphereSubMod : Module String :=
  ⟨[("lcRunReadStageSize", fun _ => lcRunReadStageSize),
    ("lcRunRailOffs", fun _ => lcRunRailOffs),
    ("lcRunSpherePrep", fun idx => lcRunSpherePrep
      (idx "lcSetSlice") (idx "lcNodeMask") (idx "lcEdgeCellTab") (idx "lcRunRailOffs")),
    ("lcRunSphereChordsCopy", fun idx => lcRunSphereChordsCopy (idx "bp.copy")),
    ("lcRunSphereChordsDescA", fun idx => lcRunSphereChordsDescA (idx "lcWrite10")),
    ("lcRunSphereChordsDescB", fun idx => lcRunSphereChordsDescB (idx "lcWrite10")),
    ("lcRunSphereChords", fun idx => lcRunSphereChords
      (idx "lcRunSphereChordsCopy") (idx "lcRunSphereChordsDescA")
      (idx "lcRunSphereChordsDescB") (idx "lcBuildChordPieces")),
    ("lcRunWriteRing4Base", fun idx => lcRunWriteRing4Base (idx "lcWrite10")),
    ("lcRunSphereSkel", fun idx => lcRunSphereSkel
      (idx "lcRunWriteRing4Base") (idx "bandBuildSkel") (idx "bp.emitMap")),
    ("lhRunPasteRing", fun idx => lhRunPasteRing
      (idx "bp.pcPeriod") (idx "lb.simplePaste") (idx "lb.remapFlags")),
    ("lcRunSpherePaste", fun idx => lcRunSpherePaste
      (idx "bp.copy") (idx "lhRunPasteRing") (idx "lcUnpackMap")),
    ("lcRunSphereCellsStepA", fun idx => lcRunSphereCellsStepA (idx "lcPieceCells")),
    ("lcRunSphereCellsStepR", fun idx => lcRunSphereCellsStepR (idx "lcPieceCells")),
    ("lcRunSphereCells", fun idx => lcRunSphereCells
      (idx "lcRunSphereCellsStepA") (idx "lcRunSphereCellsStepR")
      (idx "lcNodeMask") (idx "lcEdgeCellTab")),
    ("lcRunSphereMap", fun idx => lcRunSphereMap
      (idx "lcRunSphereSkel") (idx "lcRunSpherePaste") (idx "lcRunSphereCells")),
    ("lcRunSphereLvlCut", fun idx => lcRunSphereLvlCut
      (idx "lcSetSlice") (idx "bc.lastInMask") (idx "bp.zero")),
    ("lcRunMidPath", fun idx => lcRunMidPath (idx "lcCopyRevSlice")),
    ("lcRunSphereLvlSegsA", fun idx => lcRunSphereLvlSegsA
      (idx "lcCycleArcAvoidingProc") (idx "lcRunMidPath") (idx "lcCopyRevSlice")),
    ("lcRunSphereLvlSegsB", fun idx => lcRunSphereLvlSegsB
      (idx "lcCycleArcAvoidingProc") (idx "lcRunMidPath")),
    ("lcRunSphereLvlSegs", fun idx => lcRunSphereLvlSegs
      (idx "lcRunSphereLvlSegsA") (idx "lcRunSphereLvlSegsB")),
    ("lcRunSphereLvlTrace", fun idx => lcRunSphereLvlTrace
      (idx "bandGlueCycle") (idx "bandTraceCycle") (idx "bandSideMasks")
      (idx "bp.copy") (idx "bp.zero")),
    ("lcRunSphereLevels", fun idx => lcRunSphereLevels
      (idx "lcRunSphereLvlCut") (idx "lcRunSphereLvlSegs") (idx "lcRunSphereLvlTrace")),
    ("lcRunSphereWriteDescA", fun idx => lcRunSphereWriteDescA (idx "lcWrite10")),
    ("lcRunSphereWriteDescB", fun idx => lcRunSphereWriteDescB (idx "lcWrite10")),
    ("lcRunSphereWriteDesc", fun idx => lcRunSphereWriteDesc
      (idx "lcRunSphereWriteDescA") (idx "lcRunSphereWriteDescB"))]⟩

/-- Procedure names of `lcRunSphereSubMod`. -/
def lcRunSphereSubModNames : List String :=
  ["lcRunReadStageSize", "lcRunRailOffs", "lcRunSpherePrep",
   "lcRunSphereChordsCopy", "lcRunSphereChordsDescA", "lcRunSphereChordsDescB",
   "lcRunSphereChords", "lcRunWriteRing4Base", "lcRunSphereSkel", "lhRunPasteRing",
   "lcRunSpherePaste", "lcRunSphereCellsStepA", "lcRunSphereCellsStepR",
   "lcRunSphereCells", "lcRunSphereMap", "lcRunSphereLvlCut", "lcRunMidPath",
   "lcRunSphereLvlSegsA", "lcRunSphereLvlSegsB", "lcRunSphereLvlSegs",
   "lcRunSphereLvlTrace", "lcRunSphereLevels",
   "lcRunSphereWriteDescA", "lcRunSphereWriteDescB", "lcRunSphereWriteDesc"]

/-- External procedure names in `bandLetterCrossMod` called by procedures in
`lcRunSphereSubMod`. -/
def lcRunSphereSubModExtNames : List String :=
  ["lcSetSlice", "lcNodeMask", "lcEdgeCellTab", "lcWrite10", "lcUnpackMap",
   "lcBuildChordPieces", "lcPieceCells", "lcCopyRevSlice", "lcCycleArcAvoidingProc",
   "bc.lastInMask", "bandGlueCycle", "bandTraceCycle", "bandSideMasks",
   "bp.copy", "bp.zero", "bandBuildSkel", "bp.emitMap", "bp.pcPeriod",
   "lb.simplePaste", "lb.remapFlags"]

/-- Bundled verification of the six Stage (d) sub-procedures called by the top entry
`lcRunSphere`. -/
structure LcRunSphereSubCallsMeets (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  readSize : Meets w p (idx "lcRunReadStageSize")
    ((lcRunReadStageSizeSpec w).withCost fun _ _ => lcRunReadStageSizeCost)
  prep : Meets w p (idx "lcRunSpherePrep")
    ((lcRunSpherePrepSpec w).withCost fun x _ => lcRunSpherePrepCost x)
  chords : Meets w p (idx "lcRunSphereChords")
    ((lcRunSphereChordsSpec w).withCost fun x _ => lcRunSphereChordsCost x)
  map : Meets w p (idx "lcRunSphereMap")
    ((lcRunSphereMapSpec w).withCost fun x _ => lcRunSphereMapCost x.S)
  levels : Meets w p (idx "lcRunSphereLevels")
    ((lcRunSphereLevelsSpec w).withCost fun x _ => lcRunSphereLevelsCost x.L x.S)
  writeDesc : Meets w p (idx "lcRunSphereWriteDesc")
    ((lcRunSphereWriteDescSpec w).withCost fun _ _ => lcRunSphereWriteDescCost)

end

/-! ## 2. Name Distinctness and Determinism -/

public theorem lcRunSphereSubMod_noRand : lcRunSphereSubMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## 3. Private Callee Helpers -/

private theorem meets_of_eq {α : Type*} {w : ℕ} {p : Program} {i j : ℕ} {S : Spec α}
    (he : i = j) (h : Meets w p j S) : Meets w p i S :=
  he ▸ h

/-- `"lb.simplePaste"` meets its spec in every placement of `bandLetterBuildMod`. -/
private theorem lcRunSphereSubMod_simplePaste_meets {w : ℕ} {p : Program} {idx : String → ℕ}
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

/-- `"lcCycleArcAvoidingProc"` meets its spec in every placement of `lcGlueChordsMod` and
`bandCropMod` when `1 < 2 ^ w`. -/
private theorem lcRunSphereSubMod_arcAvoiding_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hGC : lcGlueChordsMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcCycleArcAvoidingProc")
      ((lcCycleArcAvoidingSpec w).withCost fun x _ => lcCycleArcAvoidingCost x.C.verts.length) :=
  lcCycleArcAvoiding_meets
    (hGC.get (n := "lcCycleArcAvoidingProc") (by simp [lcGlueChordsMod]; rfl))
    (cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl)))
    (lcCopyModFwd_meets (w := w) (hGC.get (n := "lcCopyModFwd") (by simp [lcGlueChordsMod]; rfl)))
    (lcCopyModBwd_meets (w := w) (hGC.get (n := "lcCopyModBwd") (by simp [lcGlueChordsMod]; rfl)))
    (lcHasEither_meets (w := w) (hGC.get (n := "lcHasEither") (by simp [lcGlueChordsMod]; rfl)))

/-- For `2 ^ w ≤ 2`, the precondition of `lcRunSphereChordsSpec` (`181 < 2 ^ w`) never holds. -/
private theorem lcRunSphereChords_meets_of_small {w : ℕ} {p : Program} {fn : ℕ} {body : Stmt}
    (hw2 : ¬ 2 < 2 ^ w) (hproc : p.procs[fn]? = some body) :
    Meets w p fn ((lcRunSphereChordsSpec w).withCost fun x _ => lcRunSphereChordsCost x) := by
  refine ⟨body, hproc, fun u args => ?_⟩
  refine Tri.mono_pre Tri.of_bot fun ρ => ?_
  dsimp only [Spec.withCost, lcRunSphereChordsSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  repeat (refine iSup_le fun _ => ?_)
  simp only [mul_assoc]
  rw [mul_left_comm (⌜ρ = argRegs args⌝ : Assn), Assn.pure_mul_le]
  rintro ⟨-, hPre⟩
  rcases hPre with ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _,
    _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hw181, _⟩
  wr_omega

/-- For `2 ^ w ≤ 2`, the precondition of `lcRunSphereLevelsSpec` (`pPasteBuf + 2142 * S + 1566 < 2 ^ w`)
never holds. -/
private theorem lcRunSphereLevels_meets_of_small {w : ℕ} {p : Program} {fn : ℕ} {body : Stmt}
    (hw2 : ¬ 2 < 2 ^ w) (hproc : p.procs[fn]? = some body) :
    Meets w p fn ((lcRunSphereLevelsSpec w).withCost fun x _ => lcRunSphereLevelsCost x.L x.S) := by
  refine ⟨body, hproc, fun u args => ?_⟩
  refine Tri.mono_pre Tri.of_bot fun ρ => ?_
  dsimp only [Spec.withCost, lcRunSphereLevelsSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine iSup_le fun pCyl => iSup_le fun pCropDesc => iSup_le fun pRectDesc =>
    iSup_le fun pPrepBuf => iSup_le fun pPasteBuf => iSup_le fun pCellsBuf =>
    iSup_le fun pLvlBuf => ?_
  simp only [mul_assoc]
  rw [mul_left_comm (⌜ρ = argRegs args⌝ : Assn), Assn.pure_mul_le]
  rintro ⟨-, hPre⟩
  have hpPa : pPasteBuf + lcRunSpherePasteSpace u.S < 2 ^ w :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold lcRunSpherePasteSpace at hpPa
  wr_omega

/-! ## 4. Main Verification Theorems (`lcRunSphereSubMod_meets_ext`) -/

/-- **Verification of all six Stage (d) sub-procedures from external-callee agreement.**
Whenever `lcRunSphereSubMod` is placed at `idx`, `bandLetterCrossMod` is placed at `idxBase`,
and `idx` agrees with `idxBase` on the 20 external callees in `lcRunSphereSubModExtNames`,
all six procedures called by the Stage (d) top entry (`lcRunReadStageSize`, `lcRunSpherePrep`,
`lcRunSphereChords`, `lcRunSphereMap`, `lcRunSphereLevels`, `lcRunSphereWriteDesc`) meet their
published specifications and explicit linear costs. -/
public theorem lcRunSphereSubMod_meets_ext {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hpl : lcRunSphereSubMod.Placed p idx)
    (hbase : bandLetterCrossMod.Placed p idxBase)
    (hA : ∀ s ∈ lcRunSphereSubModExtNames, idx s = idxBase s) :
    LcRunSphereSubCallsMeets w p idx := by
  -- Fixed sub-modules of `bandLetterCrossMod` placed at `idxBase`.
  have hGB := bandLetterCrossMod_sub_placed hbase (m := lcGlueBaseMod) (by first | mem_step | simp [lcFixedMods])
  have hGC := bandLetterCrossMod_sub_placed hbase (m := lcGlueChordsMod) (by first | mem_step | simp [lcFixedMods])
  have hBC := bandLetterCrossMod_sub_placed hbase (m := bandCropMod) (by first | mem_step | simp [lcFixedMods])
  have hBL := bandLetterCrossMod_sub_placed hbase (m := bandLayersMod) (by first | mem_step | simp [lcFixedMods])
  have hBP := bandLetterCrossMod_sub_placed hbase (m := bandPasteMod) (by first | mem_step | simp [lcFixedMods])
  have hBR := bandLetterCrossMod_sub_placed hbase (m := bandRectMod) (by first | mem_step | simp [lcFixedMods])
  have hLB := bandLetterCrossMod_sub_placed hbase (m := bandLetterBuildMod) (by first | mem_step | simp [lcFixedMods])
  -- External callees that need no lower bound on `2 ^ w`, transported to `idx`.
  have hSS := meets_of_eq (hA "lcSetSlice" (by decide))
    (lcGlueBaseMod_setSlice_meets (w := w) hGB)
  have hNM := meets_of_eq (hA "lcNodeMask" (by decide))
    (lcGlueBaseMod_nodeMask_meets (w := w) hGB)
  have hEC := meets_of_eq (hA "lcEdgeCellTab" (by decide))
    (lcGlueBaseMod_edgeCellTab_meets (w := w) hGB)
  have hW10 := meets_of_eq (hA "lcWrite10" (by decide))
    (lcGlueBaseMod_write10_meets (w := w) hGB)
  have hUM := meets_of_eq (hA "lcUnpackMap" (by decide))
    (lcGlueBaseMod_unpackMap_meets (w := w) hGB)
  have hPC := meets_of_eq (hA "lcPieceCells" (by decide))
    (lcGlueChordsMod_pieceCells_meets (w := w) hGC hGB hBL)
  have hCR := meets_of_eq (hA "lcCopyRevSlice" (by decide))
    (lcGlueChordsMod_copyRevSlice_meets (w := w) hGC)
  have hGCyc := meets_of_eq (hA "bandGlueCycle" (by decide))
    (bandLayersMod_glueCycle_meets (w := w) hBL)
  have hTCyc := meets_of_eq (hA "bandTraceCycle" (by decide))
    (bandLayersMod_traceCycle_meets (w := w) hBL)
  have hCp := meets_of_eq (hA "bp.copy" (by decide))
    (bandCopy_meets (w := w) (hBP.get (n := "bp.copy") (by simp [bandPasteMod]; rfl)))
  have hZr := meets_of_eq (hA "bp.zero" (by decide))
    (bandZero_meets (w := w) (hBP.get (n := "bp.zero") (by simp [bandPasteMod]; rfl)))
  have hZrBlk := meets_of_eq (hA "bp.zero" (by decide))
    (lcRun_bandZero_block_meets (w := w) (hBP.get (n := "bp.zero") (by simp [bandPasteMod]; rfl)))
  have hSkelB := meets_of_eq (hA "bandBuildSkel" (by decide))
    (bandPasteMod_skel_meets (w := w) hBP)
  have hEmitMap := meets_of_eq (hA "bp.emitMap" (by decide))
    (bandEmitEncodedMap_meets (w := w) (hBP.get (n := "bp.emitMap") (by simp [bandPasteMod]; rfl)))
  have hPer := meets_of_eq (hA "bp.pcPeriod" (by decide))
    (pcPeriod_meets (w := w) (hBP.get (n := "bp.pcPeriod") (by simp [bandPasteMod]; rfl)))
  have hSP := meets_of_eq (hA "lb.simplePaste" (by decide))
    (lcRunSphereSubMod_simplePaste_meets (w := w) hLB)
  have hRemap := meets_of_eq (hA "lb.remapFlags" (by decide))
    (lbRemapFlags_meets (w := w)
      (hLB.get (n := "lb.remapFlags") (by simp [bandLetterBuildMod]; rfl)))
  -- 1. `lcRunReadStageSize`
  have hReadSize := lcRunReadStageSize_meets (w := w)
    (hpl.get (n := "lcRunReadStageSize") (by simp [lcRunSphereSubMod]; rfl))
  -- 2. `lcRunSpherePrep`
  have hRO := lcRunRailOffs_meets (w := w)
    (hpl.get (n := "lcRunRailOffs") (by simp [lcRunSphereSubMod]; rfl))
  have hPrep := lcRunSpherePrep_meets
    (hpl.get (n := "lcRunSpherePrep") (by simp [lcRunSphereSubMod]; rfl))
    hSS hNM hEC hRO
  -- 3. `lcRunSphereChords`
  have hChCopy := lcRunSphereChordsCopy_meets
    (hpl.get (n := "lcRunSphereChordsCopy") (by simp [lcRunSphereSubMod]; rfl)) hCp
  have hChDA := lcRunSphereChordsDescA_meets
    (hpl.get (n := "lcRunSphereChordsDescA") (by simp [lcRunSphereSubMod]; rfl)) hW10
  have hChDB := lcRunSphereChordsDescB_meets
    (hpl.get (n := "lcRunSphereChordsDescB") (by simp [lcRunSphereSubMod]; rfl)) hW10
  have hChordsP := hpl.get (n := "lcRunSphereChords") (by simp [lcRunSphereSubMod]; rfl)
  have hChords : Meets w p (idx "lcRunSphereChords")
      ((lcRunSphereChordsSpec w).withCost fun x _ => lcRunSphereChordsCost x) := by
    by_cases hw2 : 2 < 2 ^ w
    · have hBCP := meets_of_eq (hA "lcBuildChordPieces" (by decide))
        (lcGlueChordsMod_buildChordPieces_meets hw2 hGC hGB hBC hBL hBR)
      exact lcRunSphereChords_meets hChordsP hChCopy hChDA hChDB hBCP
    · exact lcRunSphereChords_meets_of_small hw2 hChordsP
  -- 4. `lcRunSphereMap`
  have hRing4 := lcRunWriteRing4Base_meets
    (hpl.get (n := "lcRunWriteRing4Base") (by simp [lcRunSphereSubMod]; rfl)) hW10
  have hSkel := lcRunSphereSkel_meets
    (hpl.get (n := "lcRunSphereSkel") (by simp [lcRunSphereSubMod]; rfl))
    hRing4 hSkelB hEmitMap
  have hPasteRing := lhRunPasteRing_meets
    (hpl.get (n := "lhRunPasteRing") (by simp [lcRunSphereSubMod]; rfl))
    hPer hSP hRemap
  have hPaste := lcRunSpherePaste_meets
    (hpl.get (n := "lcRunSpherePaste") (by simp [lcRunSphereSubMod]; rfl))
    hCp hPasteRing hUM
  have hStepA := lcRunSphereCellsStepA_meets
    (hpl.get (n := "lcRunSphereCellsStepA") (by simp [lcRunSphereSubMod]; rfl)) hPC
  have hStepR := lcRunSphereCellsStepR_meets
    (hpl.get (n := "lcRunSphereCellsStepR") (by simp [lcRunSphereSubMod]; rfl)) hPC
  have hCells := lcRunSphereCells_meets
    (hpl.get (n := "lcRunSphereCells") (by simp [lcRunSphereSubMod]; rfl))
    hStepA hStepR hNM hEC
  have hMap := lcRunSphereMap_meets
    (hpl.get (n := "lcRunSphereMap") (by simp [lcRunSphereSubMod]; rfl))
    hSkel hPaste hCells
  -- 5. `lcRunSphereLevels`
  have hMid := lcRunMidPath_meets
    (hpl.get (n := "lcRunMidPath") (by simp [lcRunSphereSubMod]; rfl)) hCR
  have hLevelsP := hpl.get (n := "lcRunSphereLevels") (by simp [lcRunSphereSubMod]; rfl)
  have hLevels : Meets w p (idx "lcRunSphereLevels")
      ((lcRunSphereLevelsSpec w).withCost fun x _ => lcRunSphereLevelsCost x.L x.S) := by
    by_cases hw2 : 2 < 2 ^ w
    · have hw1 : 1 < 2 ^ w := by wr_omega
      have hLM := meets_of_eq (hA "bc.lastInMask" (by decide))
        (cropLastInMask_meets hw1 (hBC.get (n := "bc.lastInMask") (by simp [bandCropMod]; rfl)))
      have hAA := meets_of_eq (hA "lcCycleArcAvoidingProc" (by decide))
        (lcRunSphereSubMod_arcAvoiding_meets hw1 hGC hBC)
      have hSM := meets_of_eq (hA "bandSideMasks" (by decide))
        (bandLayersMod_sideMasks_meets hw2 hBL)
      have hCut := lcRunSphereLvlCut_meets
        (hpl.get (n := "lcRunSphereLvlCut") (by simp [lcRunSphereSubMod]; rfl))
        hSS hLM hZr
      have hSegsA := lcRunSphereLvlSegsA_meets
        (hpl.get (n := "lcRunSphereLvlSegsA") (by simp [lcRunSphereSubMod]; rfl))
        hAA hMid hCR
      have hSegsB := lcRunSphereLvlSegsB_meets
        (hpl.get (n := "lcRunSphereLvlSegsB") (by simp [lcRunSphereSubMod]; rfl))
        hAA hMid
      have hSegs := lcRunSphereLvlSegs_meets
        (hpl.get (n := "lcRunSphereLvlSegs") (by simp [lcRunSphereSubMod]; rfl))
        hSegsA hSegsB
      have hTrace := lcRunSphereLvlTrace_meets
        (hpl.get (n := "lcRunSphereLvlTrace") (by simp [lcRunSphereSubMod]; rfl))
        hGCyc hTCyc hSM hCp hZrBlk
      exact lcRunSphereLevels_meets hLevelsP hCut hSegs hTrace
    · exact lcRunSphereLevels_meets_of_small hw2 hLevelsP
  -- 6. `lcRunSphereWriteDesc`
  have hDescA := lcRunSphereWriteDescA_meets
    (hpl.get (n := "lcRunSphereWriteDescA") (by simp [lcRunSphereSubMod]; rfl)) hW10
  have hDescB := lcRunSphereWriteDescB_meets
    (hpl.get (n := "lcRunSphereWriteDescB") (by simp [lcRunSphereSubMod]; rfl)) hW10
  have hWriteDesc := lcRunSphereWriteDesc_meets
    (hpl.get (n := "lcRunSphereWriteDesc") (by simp [lcRunSphereSubMod]; rfl))
    hDescA hDescB
  exact ⟨hReadSize, hPrep, hChords, hMap, hLevels, hWriteDesc⟩

end MinorDecomp
