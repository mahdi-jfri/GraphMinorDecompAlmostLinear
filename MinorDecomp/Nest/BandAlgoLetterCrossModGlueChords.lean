/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsMain
public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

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
    (get_proc hBC "bc.peelMapScan")
    (markCycleFlags_meets hw2 (get_proc hBC "bc.markCycleFlags"))
    (traceSideScan_meets hw1 (get_proc hBC "bc.traceSideScan")
      (traceRelaxFlag_meets hw1 (get_proc hBC "bc.traceRelaxFlag")))
    (alignCycleBySide_meets hw2 (get_proc hBC "bc.alignCycleBySide"))
  have hBuild := peelMapBuild_labN_meets
    (get_proc hBC "bc.peelMapBuild")
    (collectKeptFlags_meets hw2 (get_proc hBC "bc.collectKeptFlags"))
    (copyPeeledTables_labN_meets hw1 (get_proc hBC "bc.copyPeeledTables"))
    (rewirePeelT1_meets hw1 (get_proc hBC "bc.rewirePeelT1"))
  exact peelMapSide_labN_meets
    (get_proc hBC "bc.peelMapSide") hScan hBuild

/-! ## Entry Verification Theorems for `lcGlueChordsMod` -/

public section

theorem lcGlueChordsMod_copyRevSlice_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcCopyRevSlice") ((lcCopyRevSliceSpec w).withCost fun x _ =>
      lcCopyRevSliceCost x.len) :=
  lcCopyRevSlice_meets (get_proc hpl "lcCopyRevSlice")

theorem lcGlueChordsMod_walkFace_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcWalkFace") ((lcWalkFaceSpec w).withCost fun x _ =>
      lcWalkFaceCost x.2.2.2) :=
  lcWalkFace_meets (get_proc hpl "lcWalkFace")

theorem lcGlueChordsMod_glueFlag_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcGlueFlag") ((lcGlueFlagSpec w).withCost fun x _ =>
      lcGlueFlagCost x.2.2.2.1) :=
  lcGlueFlag_meets (get_proc hpl "lcGlueFlag")

theorem lcGlueChordsMod_peelCycle_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueChordsMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcPeelCycle") ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length) :=
  lcPeelCycle_meets (get_proc hpl "lcPeelCycle")
    (bc_peelMapSide_labN_meets hw2 hBC)

theorem lcGlueChordsMod_peelNearMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueChordsMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcPeelNearMap") ((lcPeelNearMapSpec w).withCost fun x _ =>
      lcPeelNearMapCost x.A_sph.F x.Γ_top.length) :=
  lcPeelNearMap_meets (get_proc hpl "lcPeelNearMap")
    (lcGlueChordsMod_peelCycle_meets hw2 hpl hBC)

theorem lcGlueChordsMod_pieceCells_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueChordsMod.Placed p idx) (hGB : lcGlueBaseMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcPieceCells") ((lcPieceCellsSpec w).withCost fun x _ =>
      lcPieceCellsCost x) :=
  lcPieceCells_meets (get_proc hpl "lcPieceCells")
    (lcGlueBaseMod_copyCsrItem_meets hGB hBL)
    (lcMapChordRow10_meets (get_proc hpl "lcMapChordRow10")
      (lcGlueBaseMod_write10_meets hGB))

theorem lcGlueChordsMod_buildChordPieces_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueChordsMod.Placed p idx) (hGB : lcGlueBaseMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lcBuildChordPieces") ((lcBuildChordPiecesSpec w).withCost fun x _ =>
      lcBuildChordPiecesCost x.1) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hfi := cropFindIdx_meets hw1 (get_proc hBC "bc.findIdx")
  have hrc := cropRotateCopy_meets hw1
    (get_proc hBC "bc.rotateCopy")
  have hlm := cropLastInMask_meets hw1
    (get_proc hBC "bc.lastInMask")
  have hcr := lcGlueChordsMod_copyRevSlice_meets (w := w) hpl
  have hcs := lcCopySlice_meets (get_proc hpl "lcCopySlice") hcr
  have hmm := lcMinMax_meets (w := w) (get_proc hpl "lcMinMax")
  have hbb := lcBuildBank_meets (get_proc hpl "lcBuildBank") hcr
  have hc4 := lcConcat4_meets (get_proc hpl "lcConcat4") hcr
  have hwf := lcGlueChordsMod_walkFace_meets (w := w) hpl
  have hcb := lcCrossBanks_meets
    (get_proc hpl "lcCrossBanks") hfi hrc hcr hbb hc4 hwf
  have hrcb := lcRunCrossBanks_meets
    (get_proc hpl "lcRunCrossBanks") hcb
  have hss := lcSetSlice_meets_40 (w := w)
    (get_proc hGB "lcSetSlice")
  have hca := lcCycleArcAvoiding_meets
    (get_proc hpl "lcCycleArcAvoidingProc")
    hfi
    (lcCopyModFwd_meets (w := w) (get_proc hpl "lcCopyModFwd"))
    (lcCopyModBwd_meets (w := w) (get_proc hpl "lcCopyModBwd"))
    (lcHasEither_meets (w := w) (get_proc hpl "lcHasEither"))
  have hjp := lcChordPathJoin_meets
    (get_proc hpl "lcChordPathJoin") hcr
  have hcp := lcCrossChordPaths_meets
    (get_proc hpl "lcCrossChordPaths")
    hss hlm (bandLayersMod_cut_meets (w := w) hBL) hca hjp
  have hrcp := lcRunCrossPaths_meets
    (get_proc hpl "lcRunCrossPaths") hcp
  have hrrb := lcRevRailB_meets (get_proc hpl "lcRevRailB") hcr
  have hPartA := lcBuildChordPiecesA_meets
    (get_proc hpl "lcBuildChordPiecesA") hrcb hrcp hrrb
  have hchP := lcChordPiece_meets
    (get_proc hpl "lcChordPiece") hfi
    (lcChordCycle_meets (w := w) (get_proc hpl "lcChordCycle"))
    (lcGlueChordsMod_peelCycle_meets hw2 hpl hBC)
  have htp := lcTraceAndPeelChord_meets
    (get_proc hpl "lcTraceAndPeelChord")
    (bandRectMod_trace_meets (w := w) hBR) hchP (lcGlueChordsMod_glueFlag_meets (w := w) hpl)
  have hrop := lcRunOnePiece_meets
    (get_proc hpl "lcRunOnePiece") htp
  have htA := lcRunTwoPiecesA_meets
    (get_proc hpl "lcRunTwoPiecesA") hrop
  have htR := lcRunTwoPiecesR_meets
    (get_proc hpl "lcRunTwoPiecesR") hrop
  have hr4f := lcRing4FindIdx_meets
    (get_proc hpl "lcRing4FindIdx") hfi
  have hr4c := lcRing4MinMaxCorners_meets
    (get_proc hpl "lcRing4MinMaxCorners") hmm
  have hr4e := lcRing4Edges_meets
    (get_proc hpl "lcRing4Edges")
    (lcCopy4SimpleEdges_meets
      (get_proc hpl "lcCopy4SimpleEdges") hcr)
    (lcCopySlice3_meets (get_proc hpl "lcCopySlice3") hcs)
    (lcCopy4Spokes_meets (get_proc hpl "lcCopy4Spokes") hcs)
  have hr4l := lcCrossRing4Lists_meets
    (get_proc hpl "lcCrossRing4Lists") hr4f hr4c hr4e
  have hro := lcRunRing4Out_meets
    (get_proc hpl "lcRunRing4Out") hr4l
  have hPartB := lcBuildChordPiecesB_meets
    (get_proc hpl "lcBuildChordPiecesB") htA htR hro
  exact lcBuildChordPieces_meets
    (get_proc hpl "lcBuildChordPieces") hPartA hPartB

end

end MinorDecomp
