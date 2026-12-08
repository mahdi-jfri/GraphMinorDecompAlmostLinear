module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
public import MinorDecomp.Nest.L107ChildPeelAlgoMain
public import MinorDecomp.Nest.L107ChildCylPrep
public import MinorDecomp.Wall.Lemma131PeelAlgo
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Nest.L107ChildCylStage1
import MinorDecomp.Nest.L107ChildPeelLabN
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Sub-Module of `l107ChildCylCore` (`L107ChildCylCoreMod1`)

Packages Stage 1 (`"l107ChildCylStage1"`) together with all of its callees down to leaf
procedures (`l107LoadPeelSlices`, `l107ChildPeel1Or2`, `peelMapSide`, `l107CopySlice`,
`l107LiftCycle`, `markCycleFlags`, `traceSideScan`, `traceRelaxFlag`, etc.) into a
self-contained deterministic `WordRAM.Module String`.

Also exports placement theorems for the procedures shared with later stages
(`"l107c:copySlice"`, `"l107c:liftCycle"`, `"l107c:markCycleFlags"`, `"l107c:traceSideScan"`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

@[expose] public section

/-- Stage 1 sub-module of `l107ChildCylCore`: Stage 1 and all its callees (21 procedures). -/
def l107ChildCylCoreMod1 : Module String :=
  ⟨[("l107c:copySlice", fun _ => l107CopySlice),
    ("l107c:loadPeelSlices", fun i => l107LoadPeelSlices (i "l107c:copySlice")),
    ("l107c:markCycleFlags", fun _ => markCycleFlags),
    ("l107c:traceRelaxFlag", fun _ => traceRelaxFlag),
    ("l107c:traceSideScan", fun i => traceSideScan (i "l107c:traceRelaxFlag")),
    ("l107c:alignCycleBySide", fun _ => alignCycleBySideAlgo),
    ("l107c:peelMapScan", fun i => peelMapScan
      (i "l107c:markCycleFlags") (i "l107c:traceSideScan") (i "l107c:alignCycleBySide")),
    ("l107c:collectKeptFlags", fun _ => collectKeptFlags),
    ("l107c:copyPeeledTables", fun _ => copyPeeledTables),
    ("l107c:rewirePeelT1", fun _ => rewirePeelT1),
    ("l107c:peelMapBuild", fun i => peelMapBuild
      (i "l107c:collectKeptFlags") (i "l107c:copyPeeledTables") (i "l107c:rewirePeelT1")),
    ("l107c:peelMapSide", fun i => peelMapSide (i "l107c:peelMapScan") (i "l107c:peelMapBuild")),
    ("l107c:fillAndCopy", fun _ => l107FillAndCopy),
    ("l107c:peelOneCut", fun i => l107PeelOneCut (i "l107c:peelMapSide") (i "l107c:fillAndCopy")),
    ("l107c:liftCycle", fun _ => l107LiftCycle),
    ("l107c:peelTwoP1", fun i => l107PeelTwoP1 (i "l107c:peelMapSide") (i "l107c:liftCycle")),
    ("l107c:copyCompose", fun _ => l107CopyCompose),
    ("l107c:peelTwoP2", fun i => l107PeelTwoP2
      (i "l107c:peelMapSide") (i "l107c:markCycleFlags") (i "l107c:traceSideScan")
      (i "l107c:copyCompose")),
    ("l107c:peelTwoCut", fun i => l107PeelTwoCut (i "l107c:peelTwoP1") (i "l107c:peelTwoP2")),
    ("l107c:childPeel1Or2", fun i => l107ChildPeel1Or2 (i "l107c:peelOneCut") (i "l107c:peelTwoCut")),
    ("l107ChildCylStage1", fun i => l107ChildCylStage1
      (i "l107c:loadPeelSlices") (i "l107c:childPeel1Or2"))]⟩

/-- Procedure names in `l107ChildCylCoreMod1`. -/
def l107ChildCylCoreMod1Names : List String :=
  ["l107c:copySlice", "l107c:loadPeelSlices", "l107c:markCycleFlags", "l107c:traceRelaxFlag",
   "l107c:traceSideScan", "l107c:alignCycleBySide", "l107c:peelMapScan", "l107c:collectKeptFlags",
   "l107c:copyPeeledTables", "l107c:rewirePeelT1", "l107c:peelMapBuild", "l107c:peelMapSide",
   "l107c:fillAndCopy", "l107c:peelOneCut", "l107c:liftCycle", "l107c:peelTwoP1",
   "l107c:copyCompose", "l107c:peelTwoP2", "l107c:peelTwoCut", "l107c:childPeel1Or2",
   "l107ChildCylStage1"]

end

public section

theorem l107ChildCylCoreMod1_names_nodup : l107ChildCylCoreMod1.names.Nodup := by
  fast_names_nodup

theorem l107ChildCylCoreMod1_noRand : l107ChildCylCoreMod1.NoRand :=
  Module.noRand_of_check fun _ => rfl

theorem l107ChildCylCoreMod1_copySlice_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod1.Placed p idx) :
    Meets w p (idx "l107c:copySlice") ((l107CopySliceSpec w).withCost fun s _ =>
      l107CopySliceCost s.len) :=
  l107CopySlice_meets (hpl.get (n := "l107c:copySlice") (by simp [l107ChildCylCoreMod1]; rfl))

theorem l107ChildCylCoreMod1_liftCycle_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod1.Placed p idx) :
    Meets w p (idx "l107c:liftCycle") ((l107LiftCycleSpec w).withCost fun x _ =>
      l107LiftCycleCost x.1.length) :=
  l107LiftCycle_meets (hpl.get (n := "l107c:liftCycle") (by simp [l107ChildCylCoreMod1]; rfl))

theorem l107ChildCylCoreMod1_markCycleFlags_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : l107ChildCylCoreMod1.Placed p idx) :
    Meets w p (idx "l107c:markCycleFlags") ((markCycleFlagsSpec w).withCost fun x _ =>
      markCycleFlagsCost x.2.length) :=
  markCycleFlags_meets hw2 (hpl.get (n := "l107c:markCycleFlags")
    (by simp [l107ChildCylCoreMod1]; rfl))

theorem l107ChildCylCoreMod1_traceSideScan_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : l107ChildCylCoreMod1.Placed p idx) :
    Meets w p (idx "l107c:traceSideScan") ((traceSideScanSpec w).withCost fun x _ =>
      traceSideScanCost x.1) :=
  traceSideScan_meets hw1
    (hpl.get (n := "l107c:traceSideScan") (by simp [l107ChildCylCoreMod1]; rfl))
    (traceRelaxFlag_meets hw1 (hpl.get (n := "l107c:traceRelaxFlag")
      (by simp [l107ChildCylCoreMod1]; rfl)))

/-- In every placement of `l107ChildCylCoreMod1`, `"l107ChildCylStage1"` meets
`l107ChildCylStage1Spec w` with cost `l107ChildCylStage1Cost`. -/
theorem l107ChildCylCoreMod1_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod1.Placed p idx) :
    Meets w p (idx "l107ChildCylStage1") ((l107ChildCylStage1Spec w).withCost fun s _ =>
      l107ChildCylStage1Cost s.B.words.length) := by
  by_cases hw2 : 2 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    have hCopy := l107ChildCylCoreMod1_copySlice_meets (w := w) hpl
    have hLoad := l107LoadPeelSlices_meets
      (hpl.get (n := "l107c:loadPeelSlices") (by simp [l107ChildCylCoreMod1]; rfl)) hCopy
    have hMark := l107ChildCylCoreMod1_markCycleFlags_meets hw2 hpl
    have hScan := l107ChildCylCoreMod1_traceSideScan_meets hw1 hpl
    have hAlign := alignCycleBySide_meets hw2
      (hpl.get (n := "l107c:alignCycleBySide") (by simp [l107ChildCylCoreMod1]; rfl))
    have hPeelScan := peelMapScan_meets
      (hpl.get (n := "l107c:peelMapScan") (by simp [l107ChildCylCoreMod1]; rfl))
      hMark hScan hAlign
    have hPeelBuild := peelMapBuild_labN_meets
      (hpl.get (n := "l107c:peelMapBuild") (by simp [l107ChildCylCoreMod1]; rfl))
      (collectKeptFlags_meets hw2
        (hpl.get (n := "l107c:collectKeptFlags") (by simp [l107ChildCylCoreMod1]; rfl)))
      (copyPeeledTables_labN_meets hw1
        (hpl.get (n := "l107c:copyPeeledTables") (by simp [l107ChildCylCoreMod1]; rfl)))
      (rewirePeelT1_meets hw1
        (hpl.get (n := "l107c:rewirePeelT1") (by simp [l107ChildCylCoreMod1]; rfl)))
    have hPeelSide := peelMapSide_labN_meets
      (hpl.get (n := "l107c:peelMapSide") (by simp [l107ChildCylCoreMod1]; rfl))
      hPeelScan hPeelBuild
    have hOne := l107PeelOneCut_meets
      (hpl.get (n := "l107c:peelOneCut") (by simp [l107ChildCylCoreMod1]; rfl))
      hPeelSide
      (l107FillAndCopy_meets
        (hpl.get (n := "l107c:fillAndCopy") (by simp [l107ChildCylCoreMod1]; rfl)))
    have hTwoP1 := l107PeelTwoP1_meets
      (hpl.get (n := "l107c:peelTwoP1") (by simp [l107ChildCylCoreMod1]; rfl))
      hPeelSide (l107ChildCylCoreMod1_liftCycle_meets hpl)
    have hTwoP2 := l107PeelTwoP2_meets
      (hpl.get (n := "l107c:peelTwoP2") (by simp [l107ChildCylCoreMod1]; rfl))
      hPeelSide hMark hScan
      (l107CopyCompose_meets
        (hpl.get (n := "l107c:copyCompose") (by simp [l107ChildCylCoreMod1]; rfl)))
    have hTwo := l107PeelTwoCut_meets
      (hpl.get (n := "l107c:peelTwoCut") (by simp [l107ChildCylCoreMod1]; rfl))
      hTwoP1 hTwoP2
    have hPeel := l107ChildPeel1Or2_meets
      (hpl.get (n := "l107c:childPeel1Or2") (by simp [l107ChildCylCoreMod1]; rfl))
      hOne hTwo
    exact l107ChildCylStage1_meets
      (hpl.get (n := "l107ChildCylStage1") (by simp [l107ChildCylCoreMod1]; rfl))
      hLoad hPeel
  · refine ⟨_, hpl.get (n := "l107ChildCylStage1") (by simp [l107ChildCylCoreMod1]; rfl),
      fun s args => ?_⟩
    dsimp only [Spec.withCost, l107ChildCylStage1Spec]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine Tri.exists_pre fun _ => Tri.exists_pre fun _ => Tri.exists_pre fun _ => ?_
    refine (Tri.pure_pre (P := fun _ => ⊤) (Q := fun o _ =>
        ((l107ChildCylStage1Spec w).withCost fun s _ =>
          l107ChildCylStage1Cost s.B.words.length).post s args o.value)
        (fun h : 2 < 2 ^ w => absurd h hw2)).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [mul_assoc]
    exact Assn.pure_mul_le.mpr fun _ => Assn.pure_mul_le.mpr fun h =>
      Assn.le_pure_mul h.2.1 le_top

end

end MinorDecomp
