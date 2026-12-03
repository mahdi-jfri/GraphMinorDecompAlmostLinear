/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsMain
public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import WordRAM.Sep.Tactic

/-!
# Chords and Piece Glue Sub-Module for the Crosscap Letter Program (`lcGlueChordsMod`)

Packages the 38 chords, cycle-4, and piece-peeling glue procedures used by Stage (d) (`lcRunSphere`)
and Stage (e) (`lcRunHost`) of the crosscap Lemma 10.7 program:

- `lcCopyRevSlice` (`BandAlgoGlueStrip`);
- `lcPeelCycle`, `lcChordCycle`, `lcChordPiece`, `lcPeelNearMap`, `lcMapChordRow10`,
  `lcPieceCells` (`BandAlgoGluePiece`, `BandAlgoGluePiece2`);
- `lcWalkFace`, `lcGlueFlag`, `lcCopyModFwd`, `lcCopyModBwd`, `lcHasEither`,
  `lcCycleArcAvoidingProc`, `lcChordPathJoin`, `lcCopySlice`, `lcMinMax`, `lcBuildBank`,
  `lcConcat4`, `lcCrossBanks`, `lcTraceAndPeelChord`, `lcCrossChordPaths`, `lcRunOnePiece`,
  `lcRunTwoPiecesA`, `lcRunTwoPiecesR`, `lcRing4FindIdx`, `lcRing4MinMaxCorners`, `lcCopySlice3`,
  `lcCopy4SimpleEdges`, `lcCopy4Spokes`, `lcRing4Edges`, `lcCrossRing4Lists`, `lcRunCrossBanks`,
  `lcRunCrossPaths`, `lcRevRailB`, `lcRunRing4Out`, `lcBuildChordPiecesA`, `lcBuildChordPiecesB`,
  and `lcBuildChordPieces` (`BandAlgoGlueChords*`).

Proves `lcGlueChordsMod_noRand` and
verification theorems for the exported entries (`lcBuildChordPieces`, `lcPeelCycle`,
`lcPeelNearMap`, `lcPieceCells`, `lcCopyRevSlice`, `lcWalkFace`, `lcGlueFlag`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module containing the 38 chords, cycle-4, and piece-peeling glue
procedures of the crosscap Lemma 10.7 program. -/
def lcGlueChordsMod : Module String :=
  ⟨[("lcCopyRevSlice", fun _ => lcCopyRevSlice),
    ("lcPeelCycle", fun idx => lcPeelCycle (idx "bc.peelMapSide")),
    ("lcChordCycle", fun _ => lcChordCycle),
    ("lcChordPiece", fun idx => lcChordPiece
      (idx "bc.findIdx") (idx "lcChordCycle") (idx "lcPeelCycle")),
    ("lcPeelNearMap", fun idx => lcPeelNearMap (idx "lcPeelCycle")),
    ("lcMapChordRow10", fun idx => lcMapChordRow10 (idx "lcWrite10")),
    ("lcPieceCells", fun idx => lcPieceCells (idx "lcCopyCsrItem") (idx "lcMapChordRow10")),
    ("lcWalkFace", fun _ => lcWalkFace),
    ("lcGlueFlag", fun _ => lcGlueFlag),
    ("lcCopyModFwd", fun _ => lcCopyModFwd),
    ("lcCopyModBwd", fun _ => lcCopyModBwd),
    ("lcHasEither", fun _ => lcHasEither),
    ("lcCycleArcAvoidingProc", fun idx => lcCycleArcAvoidingProc
      (idx "bc.findIdx") (idx "lcCopyModFwd") (idx "lcCopyModBwd") (idx "lcHasEither")),
    ("lcChordPathJoin", fun idx => lcChordPathJoin (idx "lcCopyRevSlice")),
    ("lcCopySlice", fun idx => lcCopySlice (idx "lcCopyRevSlice")),
    ("lcMinMax", fun _ => lcMinMax),
    ("lcBuildBank", fun idx => lcBuildBank (idx "lcCopyRevSlice")),
    ("lcConcat4", fun idx => lcConcat4 (idx "lcCopyRevSlice")),
    ("lcCrossBanks", fun idx => lcCrossBanks
      (idx "bc.findIdx") (idx "bc.rotateCopy") (idx "lcCopyRevSlice")
      (idx "lcBuildBank") (idx "lcConcat4") (idx "lcWalkFace")),
    ("lcTraceAndPeelChord", fun idx => lcTraceAndPeelChord
      (idx "bandTraceRail") (idx "lcChordPiece") (idx "lcGlueFlag")),
    ("lcCrossChordPaths", fun idx => lcCrossChordPaths
      (idx "lcSetSlice") (idx "bc.lastInMask") (idx "bandCut")
      (idx "lcCycleArcAvoidingProc") (idx "lcChordPathJoin")),
    ("lcRunOnePiece", fun idx => lcRunOnePiece (idx "lcTraceAndPeelChord")),
    ("lcRunTwoPiecesA", fun idx => lcRunTwoPiecesA (idx "lcRunOnePiece")),
    ("lcRunTwoPiecesR", fun idx => lcRunTwoPiecesR (idx "lcRunOnePiece")),
    ("lcRing4FindIdx", fun idx => lcRing4FindIdx (idx "bc.findIdx")),
    ("lcRing4MinMaxCorners", fun idx => lcRing4MinMaxCorners (idx "lcMinMax")),
    ("lcCopySlice3", fun idx => lcCopySlice3 (idx "lcCopySlice")),
    ("lcCopy4SimpleEdges", fun idx => lcCopy4SimpleEdges (idx "lcCopyRevSlice")),
    ("lcCopy4Spokes", fun idx => lcCopy4Spokes (idx "lcCopySlice")),
    ("lcRing4Edges", fun idx => lcRing4Edges
      (idx "lcCopy4SimpleEdges") (idx "lcCopySlice3") (idx "lcCopy4Spokes")),
    ("lcCrossRing4Lists", fun idx => lcCrossRing4Lists
      (idx "lcRing4FindIdx") (idx "lcRing4MinMaxCorners") (idx "lcRing4Edges")),
    ("lcRunCrossBanks", fun idx => lcRunCrossBanks (idx "lcCrossBanks")),
    ("lcRunCrossPaths", fun idx => lcRunCrossPaths (idx "lcCrossChordPaths")),
    ("lcRevRailB", fun idx => lcRevRailB (idx "lcCopyRevSlice")),
    ("lcRunRing4Out", fun idx => lcRunRing4Out (idx "lcCrossRing4Lists")),
    ("lcBuildChordPiecesA", fun idx => lcBuildChordPiecesA
      (idx "lcRunCrossBanks") (idx "lcRunCrossPaths") (idx "lcRevRailB")),
    ("lcBuildChordPiecesB", fun idx => lcBuildChordPiecesB
      (idx "lcRunTwoPiecesA") (idx "lcRunTwoPiecesR") (idx "lcRunRing4Out")),
    ("lcBuildChordPieces", fun idx => lcBuildChordPieces
      (idx "lcBuildChordPiecesA") (idx "lcBuildChordPiecesB"))]⟩

/-- Procedure names of `lcGlueChordsMod`. -/
def lcGlueChordsModNames : List String :=
  ["lcCopyRevSlice", "lcPeelCycle", "lcChordCycle", "lcChordPiece", "lcPeelNearMap",
   "lcMapChordRow10", "lcPieceCells", "lcWalkFace", "lcGlueFlag", "lcCopyModFwd",
   "lcCopyModBwd", "lcHasEither", "lcCycleArcAvoidingProc", "lcChordPathJoin",
   "lcCopySlice", "lcMinMax", "lcBuildBank", "lcConcat4", "lcCrossBanks",
   "lcTraceAndPeelChord", "lcCrossChordPaths", "lcRunOnePiece", "lcRunTwoPiecesA",
   "lcRunTwoPiecesR", "lcRing4FindIdx", "lcRing4MinMaxCorners", "lcCopySlice3",
   "lcCopy4SimpleEdges", "lcCopy4Spokes", "lcRing4Edges", "lcCrossRing4Lists",
   "lcRunCrossBanks", "lcRunCrossPaths", "lcRevRailB", "lcRunRing4Out",
   "lcBuildChordPiecesA", "lcBuildChordPiecesB", "lcBuildChordPieces"]

end

public theorem lcGlueChordsMod_noRand : lcGlueChordsMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## Private Helpers -/

private theorem lcSetSlice_meets_40 {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcSetSlice) :
    Meets w p fn ((lcSetSliceSpec w).withCost fun x _ => 40 * x.2.2.1 + 25) := by
  sep_enter ⟨arr, off, len, mask0, val⟩ with hlen haW hmW hvW hw2
  let acc (i : ℕ) : List ℕ := lcSetFold ((arr.drop off).take i) val mask0
  sep_apply (show Assn.list maskPtr mask0 = Assn.list maskPtr (acc 0) by rfl)
  sep_for (fun i (st : ℕ) =>
    ⟨[arrPtr, off, len, maskPtr, mask0.length, val, i, st], i ≤ len, 31 * (len - i) + 5,
     [Assn.list arrPtr arr, Assn.list maskPtr (acc i)]⟩) with x0
  · have hi : i < len := by wr_omega
    have haccL : (acc i).length = mask0.length := lcSetFold_length _ _ _
    have hstep : acc (i + 1) =
        if arr[off + i]'(by wr_omega) < mask0.length then (acc i).set (arr[off + i]'(by wr_omega)) val
        else acc i := by
      simp only [acc, List.take_succ_eq_append_getElem (by simp; wr_omega : i < (arr.drop off).length),
        lcSetFold, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_drop]
      rw [show (List.foldl (fun a v => if v < a.length then a.set v val else a) mask0
          (List.take i (List.drop off arr))).length = mask0.length from haccL]
    sep_step
    sep_step
    · rw [hstep, ite_eq_left (by wr_omega)]
      sep_run
    · rw [hstep, ite_eq_right (by wr_omega)]
      sep_run
  · sep_run

private theorem bc_peelMapSide_labN_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "bc.peelMapSide") ((peelMapSideLabNSpec w).withCost fun s _ =>
      peelMapSideCost s.M.F s.C.length) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hScan := peelMapScan_meets
    (hBC.get (n := "bc.peelMapScan") (by simp [bandCropMod]; rfl))
    (markCycleFlags_meets hw2 (hBC.get (n := "bc.markCycleFlags") (by simp [bandCropMod]; rfl)))
    (traceSideScan_meets hw1 (hBC.get (n := "bc.traceSideScan") (by simp [bandCropMod]; rfl))
      (traceRelaxFlag_meets hw1 (hBC.get (n := "bc.traceRelaxFlag")
        (by simp [bandCropMod]; rfl))))
    (alignCycleBySide_meets hw2 (hBC.get (n := "bc.alignCycleBySide")
      (by simp [bandCropMod]; rfl)))
  have hBuild := peelMapBuild_labN_meets
    (hBC.get (n := "bc.peelMapBuild") (by simp [bandCropMod]; rfl))
    (collectKeptFlags_meets hw2 (hBC.get (n := "bc.collectKeptFlags")
      (by simp [bandCropMod]; rfl)))
    (copyPeeledTables_labN_meets hw1 (hBC.get (n := "bc.copyPeeledTables")
      (by simp [bandCropMod]; rfl)))
    (rewirePeelT1_meets hw1 (hBC.get (n := "bc.rewirePeelT1") (by simp [bandCropMod]; rfl)))
  exact peelMapSide_labN_meets
    (hBC.get (n := "bc.peelMapSide") (by simp [bandCropMod]; rfl)) hScan hBuild

/-! ## Entry Verification Theorems for `lcGlueChordsMod` -/

public section

theorem lcGlueChordsMod_copyRevSlice_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcCopyRevSlice") ((lcCopyRevSliceSpec w).withCost fun x _ =>
      lcCopyRevSliceCost x.len) :=
  lcCopyRevSlice_meets (hpl.get (n := "lcCopyRevSlice") (by simp [lcGlueChordsMod]; rfl))

theorem lcGlueChordsMod_walkFace_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcWalkFace") ((lcWalkFaceSpec w).withCost fun x _ =>
      lcWalkFaceCost x.2.2.2) :=
  lcWalkFace_meets (hpl.get (n := "lcWalkFace") (by simp [lcGlueChordsMod]; rfl))

theorem lcGlueChordsMod_glueFlag_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcGlueFlag") ((lcGlueFlagSpec w).withCost fun x _ =>
      lcGlueFlagCost x.2.2.2.1) :=
  lcGlueFlag_meets (hpl.get (n := "lcGlueFlag") (by simp [lcGlueChordsMod]; rfl))

theorem lcGlueChordsMod_peelCycle_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueChordsMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcPeelCycle") ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length) :=
  lcPeelCycle_meets (hpl.get (n := "lcPeelCycle") (by simp [lcGlueChordsMod]; rfl))
    (bc_peelMapSide_labN_meets hw2 hBC)

theorem lcGlueChordsMod_peelNearMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueChordsMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcPeelNearMap") ((lcPeelNearMapSpec w).withCost fun x _ =>
      lcPeelNearMapCost x.A_sph.F x.Γ_top.length) :=
  lcPeelNearMap_meets (hpl.get (n := "lcPeelNearMap") (by simp [lcGlueChordsMod]; rfl))
    (lcGlueChordsMod_peelCycle_meets hw2 hpl hBC)

theorem lcGlueChordsMod_pieceCells_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) (hGB : lcGlueBaseMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcPieceCells") ((lcPieceCellsSpec w).withCost fun x _ =>
      lcPieceCellsCost x) :=
  lcPieceCells_meets (hpl.get (n := "lcPieceCells") (by simp [lcGlueChordsMod]; rfl))
    (lcGlueBaseMod_copyCsrItem_meets hGB hBL)
    (lcMapChordRow10_meets (hpl.get (n := "lcMapChordRow10") (by simp [lcGlueChordsMod]; rfl))
      (lcGlueBaseMod_write10_meets hGB))

theorem lcGlueChordsMod_buildChordPieces_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueChordsMod.Placed p idx) (hGB : lcGlueBaseMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lcBuildChordPieces") ((lcBuildChordPiecesSpec w).withCost fun x _ =>
      lcBuildChordPiecesCost x.1) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hfi := cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
  have hrc := cropRotateCopy_meets hw1
    (hBC.get (n := "bc.rotateCopy") (by simp [bandCropMod]; rfl))
  have hlm := cropLastInMask_meets hw1
    (hBC.get (n := "bc.lastInMask") (by simp [bandCropMod]; rfl))
  have hcr := lcGlueChordsMod_copyRevSlice_meets (w := w) hpl
  have hcs := lcCopySlice_meets (hpl.get (n := "lcCopySlice") (by simp [lcGlueChordsMod]; rfl)) hcr
  have hmm := lcMinMax_meets (w := w) (hpl.get (n := "lcMinMax") (by simp [lcGlueChordsMod]; rfl))
  have hbb := lcBuildBank_meets (hpl.get (n := "lcBuildBank") (by simp [lcGlueChordsMod]; rfl)) hcr
  have hc4 := lcConcat4_meets (hpl.get (n := "lcConcat4") (by simp [lcGlueChordsMod]; rfl)) hcr
  have hwf := lcGlueChordsMod_walkFace_meets (w := w) hpl
  have hcb := lcCrossBanks_meets
    (hpl.get (n := "lcCrossBanks") (by simp [lcGlueChordsMod]; rfl)) hfi hrc hcr hbb hc4 hwf
  have hrcb := lcRunCrossBanks_meets
    (hpl.get (n := "lcRunCrossBanks") (by simp [lcGlueChordsMod]; rfl)) hcb
  have hss := lcSetSlice_meets_40 (w := w)
    (hGB.get (n := "lcSetSlice") (by simp [lcGlueBaseMod]; rfl))
  have hca := lcCycleArcAvoiding_meets
    (hpl.get (n := "lcCycleArcAvoidingProc") (by simp [lcGlueChordsMod]; rfl))
    hfi
    (lcCopyModFwd_meets (w := w) (hpl.get (n := "lcCopyModFwd") (by simp [lcGlueChordsMod]; rfl)))
    (lcCopyModBwd_meets (w := w) (hpl.get (n := "lcCopyModBwd") (by simp [lcGlueChordsMod]; rfl)))
    (lcHasEither_meets (w := w) (hpl.get (n := "lcHasEither") (by simp [lcGlueChordsMod]; rfl)))
  have hjp := lcChordPathJoin_meets
    (hpl.get (n := "lcChordPathJoin") (by simp [lcGlueChordsMod]; rfl)) hcr
  have hcp := lcCrossChordPaths_meets
    (hpl.get (n := "lcCrossChordPaths") (by simp [lcGlueChordsMod]; rfl))
    hss hlm (bandLayersMod_cut_meets (w := w) hBL) hca hjp
  have hrcp := lcRunCrossPaths_meets
    (hpl.get (n := "lcRunCrossPaths") (by simp [lcGlueChordsMod]; rfl)) hcp
  have hrrb := lcRevRailB_meets (hpl.get (n := "lcRevRailB") (by simp [lcGlueChordsMod]; rfl)) hcr
  have hPartA := lcBuildChordPiecesA_meets
    (hpl.get (n := "lcBuildChordPiecesA") (by simp [lcGlueChordsMod]; rfl)) hrcb hrcp hrrb
  have hchP := lcChordPiece_meets
    (hpl.get (n := "lcChordPiece") (by simp [lcGlueChordsMod]; rfl)) hfi
    (lcChordCycle_meets (w := w) (hpl.get (n := "lcChordCycle") (by simp [lcGlueChordsMod]; rfl)))
    (lcGlueChordsMod_peelCycle_meets hw2 hpl hBC)
  have htp := lcTraceAndPeelChord_meets
    (hpl.get (n := "lcTraceAndPeelChord") (by simp [lcGlueChordsMod]; rfl))
    (bandRectMod_trace_meets (w := w) hBR) hchP (lcGlueChordsMod_glueFlag_meets (w := w) hpl)
  have hrop := lcRunOnePiece_meets
    (hpl.get (n := "lcRunOnePiece") (by simp [lcGlueChordsMod]; rfl)) htp
  have htA := lcRunTwoPiecesA_meets
    (hpl.get (n := "lcRunTwoPiecesA") (by simp [lcGlueChordsMod]; rfl)) hrop
  have htR := lcRunTwoPiecesR_meets
    (hpl.get (n := "lcRunTwoPiecesR") (by simp [lcGlueChordsMod]; rfl)) hrop
  have hr4f := lcRing4FindIdx_meets
    (hpl.get (n := "lcRing4FindIdx") (by simp [lcGlueChordsMod]; rfl)) hfi
  have hr4c := lcRing4MinMaxCorners_meets
    (hpl.get (n := "lcRing4MinMaxCorners") (by simp [lcGlueChordsMod]; rfl)) hmm
  have hr4e := lcRing4Edges_meets
    (hpl.get (n := "lcRing4Edges") (by simp [lcGlueChordsMod]; rfl))
    (lcCopy4SimpleEdges_meets
      (hpl.get (n := "lcCopy4SimpleEdges") (by simp [lcGlueChordsMod]; rfl)) hcr)
    (lcCopySlice3_meets (hpl.get (n := "lcCopySlice3") (by simp [lcGlueChordsMod]; rfl)) hcs)
    (lcCopy4Spokes_meets (hpl.get (n := "lcCopy4Spokes") (by simp [lcGlueChordsMod]; rfl)) hcs)
  have hr4l := lcCrossRing4Lists_meets
    (hpl.get (n := "lcCrossRing4Lists") (by simp [lcGlueChordsMod]; rfl)) hr4f hr4c hr4e
  have hro := lcRunRing4Out_meets
    (hpl.get (n := "lcRunRing4Out") (by simp [lcGlueChordsMod]; rfl)) hr4l
  have hPartB := lcBuildChordPiecesB_meets
    (hpl.get (n := "lcBuildChordPiecesB") (by simp [lcGlueChordsMod]; rfl)) htA htR hro
  exact lcBuildChordPieces_meets
    (hpl.get (n := "lcBuildChordPieces") (by simp [lcGlueChordsMod]; rfl)) hPartA hPartB

end

end MinorDecomp
