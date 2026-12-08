/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostTop
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSize
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkelA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkelLists
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkelEdges
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkel
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgePairs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgesA
import MinorDecomp.Wram.FastNames
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgesB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgesC
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPrims
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPeelFar
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPeelNear
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPeelPack
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoPaste
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPaste
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPasteA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEmit
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEmit1
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoEmit
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostEmit
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoLetterHandleMod
import MinorDecomp.Nest.BandAlgoLetterHandleModGlue
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueHost
import MinorDecomp.Nest.BandAlgoPasteMain
import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoGlueHandle2Far
import MinorDecomp.Nest.BandAlgoGlueHostPrims
import MinorDecomp.Surface.PasteScan
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Module of the Handle Letter Program (`lhRunHostMod`)

The handle letter program is closed by `bandLetterHandleMod_closed`
(`Nest/Lemma107ContractClose.lean`) from three stage modules. This file gives the module of
Stage (e), in the form that theorem asks for: a module `lhRunHostMod` with entry `"lhRunHost"`,
no randomness, distinct names, and, in every placement, the entry meets `lhRunMainHostSpec`.

The module holds the entry `lhRunHost`, its 38 sub-procedures `lhRunHost*`, and four helpers
that no fixed module of `bandLetterHandleMod` holds (`lcRunRange`, `lhRunPasteRing`,
`lcRunHostEmitNear`, `lcRunHostEmitRend`). The other callees (`lhHostLists`, `lcPeelCycle`,
`bl.copyOff`, `bandBuildSkel`, and so on) are procedures of `bandLetterHandleMod`. A stage
module calls them by name: outside its own names, its placement agrees with the placement of
`bandLetterHandleMod`.

- `lhRunHostMod_calls_meets`: in every placement, the five calls of the entry meet their specs.
- `LhRunHostEntryMeets`: the statement that the entry meets its stage spec `lhRunHostSpec` when
  its five calls meet theirs. `lhRunHost_meets` proves it. It is the one hypothesis of this file.
- `lhRunHostMod_stage_meets`: from `LhRunHostEntryMeets`, the entry meets `lhRunMainHostSpec` in
  every placement, which is the Stage (e) hypothesis `hEM` of `bandLetterHandleMod_closed`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The Stage (e) module of the handle letter program: the entry `lhRunHost`, its
sub-procedures, and the helpers `lcRunRange`, `lhRunPasteRing`, `lcRunHostEmitNear` and
`lcRunHostEmitRend`. The other callees are procedures of `bandLetterHandleMod`. -/
def lhRunHostMod : Module String :=
  ⟨[("lhRunHostReadSizeA", fun _ => lhRunHostReadSizeA),
    ("lhRunHostReadSizeB", fun _ => lhRunHostReadSizeB),
    ("lhRunHostReadSizeC", fun _ => lhRunHostReadSizeC),
    ("lhRunHostReadSize", fun idx => lhRunHostReadSize
      (idx "lhRunHostReadSizeA") (idx "lhRunHostReadSizeB") (idx "lhRunHostReadSizeC")),
    ("lhRunHostEnds4", fun _ => lhRunHostEnds4),
    ("lhRunHostEnds8", fun idx => lhRunHostEnds8 (idx "lhRunHostEnds4")),
    ("lhRunHostSkelLists", fun idx => lhRunHostSkelLists
      (idx "lhRunHostEnds8") (idx "lhHostLists")),
    ("lhRunHostEdgePair", fun idx => lhRunHostEdgePair
      (idx "lhHostAppendInner") (idx "lhHostAppendSide")),
    ("lhRunHostSidePair", fun idx => lhRunHostSidePair (idx "lhHostAppendSide")),
    ("lhRunHostEdgePairIdx", fun idx => lhRunHostEdgePairIdx (idx "lhRunHostEdgePair")),
    ("lhRunHostSidePairIdx", fun idx => lhRunHostSidePairIdx (idx "lhRunHostSidePair")),
    ("lhRunHostEdges03", fun idx => lhRunHostEdges03 (idx "lhRunHostEdgePairIdx")),
    ("lhRunHostEdges47", fun idx => lhRunHostEdges47 (idx "lhRunHostEdgePairIdx")),
    ("lhRunHostEdges811", fun idx => lhRunHostEdges811 (idx "lhRunHostSidePairIdx")),
    ("lhRunHostSkelEdges", fun idx => lhRunHostSkelEdges
      (idx "lhRunHostEdges03") (idx "lhRunHostEdges47") (idx "lhRunHostEdges811")),
    ("lhRunHostWriteT1", fun idx => lhRunHostWriteT1 (idx "lcWrite10")),
    ("lhRunHostWriteVCls", fun idx => lhRunHostWriteVCls (idx "lcWrite10")),
    ("lhRunHostSkelMap", fun idx => lhRunHostSkelMap
      (idx "lhRunHostWriteT1") (idx "lhRunHostWriteVCls") (idx "bandBuildSkel")),
    ("lhRunHostSkel", fun idx => lhRunHostSkel
      (idx "lhRunHostSkelLists") (idx "lhRunHostSkelEdges") (idx "lhRunHostSkelMap")),
    ("lhRunHostDoSkel", fun idx => lhRunHostDoSkel (idx "lhRunHostSkel")),
    ("lhRunHostPeelFar", fun idx => lhRunHostPeelFar
      (idx "lhFarCycleProc") (idx "lcPeelCycle") (idx "bp.emitMap")),
    ("lhRunHostPeelNear", fun idx => lhRunHostPeelNear (idx "lcPeelNearMap") (idx "bp.emitMap")),
    ("lhRunHostPackCh2", fun idx => lhRunHostPackCh2 (idx "bl.copyOff")),
    ("lhRunHostPackCh4", fun idx => lhRunHostPackCh4 (idx "bl.copyOff")),
    ("lhRunHostPeelFarSlice", fun idx => lhRunHostPeelFarSlice (idx "lhRunHostPeelFar")),
    ("lhRunHostDoPeelA", fun idx => lhRunHostDoPeelA
      (idx "lhRunHostPackCh4") (idx "lhRunHostPeelFarSlice")),
    ("lhRunHostDoPeelR", fun idx => lhRunHostDoPeelR
      (idx "lhRunHostPackCh2") (idx "lhRunHostPeelFarSlice")),
    ("lhRunHostDoPeelN", fun idx => lhRunHostDoPeelN (idx "lhRunHostPeelNear")),
    ("lhRunHostDoPeels", fun idx => lhRunHostDoPeels
      (idx "lhRunHostDoPeelA") (idx "lhRunHostDoPeelR") (idx "lhRunHostDoPeelN")),
    ("lcRunRange", fun _ => lcRunRange),
    ("lhRunHostInitTrack", fun idx => lhRunHostInitTrack (idx "lcRunRange")),
    ("lhRunPasteRing", fun idx => lhRunPasteRing
      (idx "bp.pcPeriod") (idx "lb.simplePaste") (idx "lb.remapFlags")),
    ("lhRunHostPaste", fun idx => lhRunHostPaste
      (idx "lhHostFlags") (idx "lhRunHostInitTrack") (idx "lhRunPasteRing")),
    ("lhRunHostPasteSlice", fun idx => lhRunHostPasteSlice (idx "lhRunHostPaste")),
    ("lhRunHostDoPaste", fun idx => lhRunHostDoPaste (idx "lhRunHostPasteSlice")),
    ("lhRunHostEmitOne", fun idx => lhRunHostEmitOne (idx "lcEmitFarCells")),
    ("lhRunHostEmitFar3", fun idx => lhRunHostEmitFar3 (idx "lhRunHostEmitOne")),
    ("lcRunHostEmitNear", fun idx => lcRunHostEmitNear
      (idx "lcFlagLabels") (idx "bl.copyOff") (idx "lcEmitFarCells")),
    ("lhRunHostEmitNearD", fun idx => lhRunHostEmitNearD (idx "lcRunHostEmitNear")),
    ("lhRunHostEmitCells", fun idx => lhRunHostEmitCells
      (idx "lhRunHostEmitNearD") (idx "lhRunHostEmitFar3")),
    ("lcRunHostEmitRend", fun idx => lcRunHostEmitRend (idx "lcBuildHostRend")),
    ("lhRunHostDoEmit", fun idx => lhRunHostDoEmit
      (idx "lhRunHostEmitCells") (idx "lcRunHostEmitRend")),
    ("lhRunHost", fun idx => lhRunHost
      (idx "lhRunHostReadSize") (idx "lhRunHostDoSkel") (idx "lhRunHostDoPeels")
      (idx "lhRunHostDoPaste") (idx "lhRunHostDoEmit"))]⟩

/-- Procedure names of `lhRunHostMod`. -/
def lhRunHostModNames : List String :=
  ["lhRunHostReadSizeA", "lhRunHostReadSizeB", "lhRunHostReadSizeC", "lhRunHostReadSize",
   "lhRunHostEnds4", "lhRunHostEnds8", "lhRunHostSkelLists", "lhRunHostEdgePair",
   "lhRunHostSidePair", "lhRunHostEdgePairIdx", "lhRunHostSidePairIdx", "lhRunHostEdges03",
   "lhRunHostEdges47", "lhRunHostEdges811", "lhRunHostSkelEdges", "lhRunHostWriteT1",
   "lhRunHostWriteVCls", "lhRunHostSkelMap", "lhRunHostSkel", "lhRunHostDoSkel",
   "lhRunHostPeelFar", "lhRunHostPeelNear", "lhRunHostPackCh2", "lhRunHostPackCh4",
   "lhRunHostPeelFarSlice", "lhRunHostDoPeelA", "lhRunHostDoPeelR", "lhRunHostDoPeelN",
   "lhRunHostDoPeels", "lcRunRange", "lhRunHostInitTrack", "lhRunPasteRing", "lhRunHostPaste",
   "lhRunHostPasteSlice", "lhRunHostDoPaste", "lhRunHostEmitOne", "lhRunHostEmitFar3",
   "lcRunHostEmitNear", "lhRunHostEmitNearD", "lhRunHostEmitCells", "lcRunHostEmitRend",
   "lhRunHostDoEmit", "lhRunHost"]

/-- **The entry of Stage (e) meets its stage spec.** For every program, if the five calls of
`lhRunHost` (read the size, build the skeleton, peel, paste, emit) meet their specs, then
`lhRunHost` meets `lhRunHostSpec` with time `lhRunHostCost`. `lhRunHost_meets` proves this. -/
def LhRunHostEntryMeets : Prop :=
  ∀ (w : ℕ) (p : Program) (fn readSizeP doSkelP doPeelsP doPasteP doEmitP : ℕ),
    p.procs[fn]? = some (lhRunHost readSizeP doSkelP doPeelsP doPasteP doEmitP) →
    Meets w p readSizeP ((lhRunHostReadSizeSpec w).withCost fun _ _ => lhRunHostReadSizeCost) →
    Meets w p doSkelP ((lhRunHostDoSkelSpec w).withCost fun x _ => lhRunHostDoSkelCost x) →
    Meets w p doPeelsP ((lhRunHostDoPeelsSpec w).withCost fun x _ => lhRunHostDoPeelsCost x) →
    Meets w p doPasteP ((lhRunHostDoPasteSpec w).withCost fun x _ => lhRunHostDoPasteCost x) →
    Meets w p doEmitP ((lhRunHostDoEmitSpec w).withCost fun x _ => lhRunHostDoEmitCost x) →
    Meets w p fn ((lhRunHostSpec w).withCost fun x _ => lhRunHostCost x.1.idx x.1.st)

end

public theorem lhRunHostMod_names : lhRunHostMod.names = lhRunHostModNames := rfl

public theorem lhRunHostMod_names_nodup : lhRunHostMod.names.Nodup := by
  rw [lhRunHostMod_names]; fast_names_nodup

public theorem lhRunHostMod_noRand : lhRunHostMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- A procedure index equal to another meets the same specs. -/
private theorem meets_of_eq {α : Type*} {w : ℕ} {p : Program} {i j : ℕ} {S : Spec α}
    (he : i = j) (h : Meets w p j S) : Meets w p i S :=
  he ▸ h

/-- `"lb.simplePaste"` meets its spec in every placement of `bandLetterBuildMod`. -/
private theorem lhRunHostMod_simplePaste_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hLB : bandLetterBuildMod.Placed p idx) :
    Meets w p (idx "lb.simplePaste")
      ((lbSimplePasteSpec w).withCost fun x _ => lbSimplePasteCost x.M₁.F x.M₂.F) := by
  have hMark := pcMark_meets (w := w)
    (get_proc hLB "lb.pcMark")
  have hRank := pcRank_meets (w := w)
    (get_proc hLB "lb.pcRank")
  have hEA := pcEmitA_meets (w := w)
    (get_proc hLB "lb.pcEmitA")
  have hET := pcEmitT2_meets (w := w)
    (get_proc hLB "lb.pcEmitT2")
  have hEL := pcEmitL_meets (w := w)
    (get_proc hLB "lb.pcEmitL")
  have hEM := pcEmitMap_meets (w := w)
    (get_proc hLB "lb.pcEmitMap") hEA hET hEL
  exact lbSimplePaste_meets (w := w)
    (get_proc hLB "lb.simplePaste")
    (hMark.withCost_mono fun _ _ => by wr_omega) hRank hEM

/-- `"lhFarCycleProc"` meets its spec in every placement of `lhGlueMod` and `lcGlueHostMod`. -/
private theorem lhRunHostMod_farCycle_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hLG : lhGlueMod.Placed p idx) (hGH : lcGlueHostMod.Placed p idx) :
    Meets w p (idx "lhFarCycleProc")
      ((lhFarCycleProcSpec w).withCost fun x _ => lhFarCycleProcCost x) := by
  have hfp := lcFaceStepPow_meets (w := w)
    (get_proc hGH "lcFaceStepPow")
  have hstep := lhFarCycleStep_meets
    (get_proc hLG "lhFarCycleStep") hfp
  exact lhFarCycleProc_meets (get_proc hLG "lhFarCycleProc")
    hfp hstep

/-- **The five calls of the Stage (e) entry.** Assume `2 < 2 ^ w`, a placement `idx` of
`lhRunHostMod` and a placement `idxBase` of `bandLetterHandleMod` that agree outside the names of
`lhRunHostMod`. Then the read-size, skeleton, peel, paste and emit procedures of `lhRunHostMod`
meet their specs.

Each callee from `bandLetterHandleMod` meets its spec at its `idxBase` index, by the theorems of
the fixed modules. By the agreement, this index is also its `idx` index. The procedures of
`lhRunHostMod` then follow bottom-up from their `_meets` theorems. The bound on `w` is used by
four callees of `bandLetterHandleMod` (`lhHostAppendSide`, `lhHostLists`, `lhHostFlags`,
`lcPeelCycle`). -/
public theorem lhRunHostMod_calls_meets {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lhRunHostMod.Placed p idx)
    (hbase : bandLetterHandleMod.Placed p idxBase)
    (hA : ∀ s, s ∉ lhRunHostModNames → idx s = idxBase s) :
    Meets w p (idx "lhRunHostReadSize")
        ((lhRunHostReadSizeSpec w).withCost fun _ _ => lhRunHostReadSizeCost) ∧
      Meets w p (idx "lhRunHostDoSkel")
        ((lhRunHostDoSkelSpec w).withCost fun x _ => lhRunHostDoSkelCost x) ∧
      Meets w p (idx "lhRunHostDoPeels")
        ((lhRunHostDoPeelsSpec w).withCost fun x _ => lhRunHostDoPeelsCost x) ∧
      Meets w p (idx "lhRunHostDoPaste")
        ((lhRunHostDoPasteSpec w).withCost fun x _ => lhRunHostDoPasteCost x) ∧
      Meets w p (idx "lhRunHostDoEmit")
        ((lhRunHostDoEmitSpec w).withCost fun x _ => lhRunHostDoEmitCost x) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  -- The fixed modules of `bandLetterHandleMod` are placed at `idxBase`.
  have hGB := bandLetterHandleMod_sub_placed hbase (m := lcGlueBaseMod) (by mem_step)
  have hGC := bandLetterHandleMod_sub_placed hbase (m := lcGlueChordsMod) (by mem_step)
  have hGH := bandLetterHandleMod_sub_placed hbase (m := lcGlueHostMod) (by mem_step)
  have hLG := bandLetterHandleMod_sub_placed hbase (m := lhGlueMod) (by mem_step)
  have hBC := bandLetterHandleMod_sub_placed hbase (m := bandCropMod) (by mem_step)
  have hBL := bandLetterHandleMod_sub_placed hbase (m := bandLayersMod) (by mem_step)
  have hBP := bandLetterHandleMod_sub_placed hbase (m := bandPasteMod) (by mem_step)
  have hLB := bandLetterHandleMod_sub_placed hbase
    (m := bandLetterBuildMod) (by mem_step)
  -- The callees from `bandLetterHandleMod`, at their `idx` index.
  have hInner := meets_of_eq (hA "lhHostAppendInner" (by decide))
    (lhGlueMod_hostAppendInner_meets (w := w) hLG hBL)
  have hSide := meets_of_eq (hA "lhHostAppendSide" (by decide))
    (lhGlueMod_hostAppendSide_meets hw1 hLG hGH hBC hBL)
  have hLists := meets_of_eq (hA "lhHostLists" (by decide))
    (lhGlueMod_hostLists_meets hw1 hLG hGH hBC)
  have hFlags := meets_of_eq (hA "lhHostFlags" (by decide))
    (lhGlueMod_hostFlags_meets hw1 hLG hGH hBC)
  have hFar := meets_of_eq (hA "lhFarCycleProc" (by decide))
    (lhRunHostMod_farCycle_meets (w := w) hLG hGH)
  have hPeelC := meets_of_eq (hA "lcPeelCycle" (by decide))
    (lcGlueChordsMod_peelCycle_meets hw2 hGC hBC)
  have hPeelN := meets_of_eq (hA "lcPeelNearMap" (by decide))
    (lcGlueChordsMod_peelNearMap_meets hw2 hGC hBC)
  have hW10 := meets_of_eq (hA "lcWrite10" (by decide))
    (lcGlueBaseMod_write10_meets (w := w) hGB)
  have hFL := meets_of_eq (hA "lcFlagLabels" (by decide))
    (lcGlueBaseMod_flagLabels_meets (w := w) hGB)
  have hCopy := meets_of_eq (hA "bl.copyOff" (by decide))
    (layerCopyOff_meets (w := w) (get_proc hBL "bl.copyOff"))
  have hEmitMap := meets_of_eq (hA "bp.emitMap" (by decide))
    (bandEmitEncodedMap_meets (w := w)
      (get_proc hBP "bp.emitMap"))
  have hSkelB := meets_of_eq (hA "bandBuildSkel" (by decide))
    (bandPasteMod_skel_meets (w := w) hBP)
  have hPer := meets_of_eq (hA "bp.pcPeriod" (by decide))
    (pcPeriod_meets (w := w) (get_proc hBP "bp.pcPeriod"))
  have hSP := meets_of_eq (hA "lb.simplePaste" (by decide))
    (lhRunHostMod_simplePaste_meets (w := w) hLB)
  have hRemap := meets_of_eq (hA "lb.remapFlags" (by decide))
    (lbRemapFlags_meets (w := w)
      (get_proc hLB "lb.remapFlags"))
  have hEF := meets_of_eq (hA "lcEmitFarCells" (by decide))
    (lcGlueHostMod_emitFarCells_meets (w := w) hGH hGB hBL)
  have hBHR := meets_of_eq (hA "lcBuildHostRend" (by decide))
    (lcGlueHostMod_buildHostRend_meets (w := w) hGH hBL)
  -- Read the size.
  have hRA := lhRunHostReadSizeA_meets (w := w)
    (get_proc hpl "lhRunHostReadSizeA")
  have hRB := lhRunHostReadSizeB_meets (w := w)
    (get_proc hpl "lhRunHostReadSizeB")
  have hRC := lhRunHostReadSizeC_meets (w := w)
    (get_proc hpl "lhRunHostReadSizeC")
  have hRS := lhRunHostReadSize_meets
    (get_proc hpl "lhRunHostReadSize") hRA hRB hRC
  -- Build the skeleton.
  have hE4 := lhRunHostEnds4_meets (w := w)
    (get_proc hpl "lhRunHostEnds4")
  have hE8 := lhRunHostEnds8_meets
    (get_proc hpl "lhRunHostEnds8") hE4
  have hSL := lhRunHostSkelLists_meets
    (get_proc hpl "lhRunHostSkelLists") hE8 hLists
  have hEP := lhRunHostEdgePair_meets
    (get_proc hpl "lhRunHostEdgePair") hInner hSide
  have hSPr := lhRunHostSidePair_meets
    (get_proc hpl "lhRunHostSidePair") hSide
  have hEPI := lhRunHostEdgePairIdx_meets
    (get_proc hpl "lhRunHostEdgePairIdx") hEP
  have hSPI := lhRunHostSidePairIdx_meets
    (get_proc hpl "lhRunHostSidePairIdx") hSPr
  have h03 := lhRunHostEdges03_meets
    (get_proc hpl "lhRunHostEdges03") hEPI
  have h47 := lhRunHostEdges47_meets
    (get_proc hpl "lhRunHostEdges47") hEPI
  have h811 := lhRunHostEdges811_meets
    (get_proc hpl "lhRunHostEdges811") hSPI
  have hSE := lhRunHostSkelEdges_meets
    (get_proc hpl "lhRunHostSkelEdges") h03 h47 h811
  have hT1 := lhRunHostWriteT1_meets
    (get_proc hpl "lhRunHostWriteT1") hW10
  have hVC := lhRunHostWriteVCls_meets
    (get_proc hpl "lhRunHostWriteVCls") hW10
  have hSM := lhRunHostSkelMap_meets
    (get_proc hpl "lhRunHostSkelMap") hT1 hVC hSkelB
  have hSk := lhRunHostSkel_meets
    (get_proc hpl "lhRunHostSkel") hSL hSE hSM
  have hDoSkel := lhRunHostDoSkel_meets
    (get_proc hpl "lhRunHostDoSkel") hSk
  -- Peel.
  have hPF := lhRunHostPeelFar_meets
    (get_proc hpl "lhRunHostPeelFar") hFar hPeelC hEmitMap
  have hPNr := lhRunHostPeelNear_meets
    (get_proc hpl "lhRunHostPeelNear") hPeelN hEmitMap
  have hP2 := lhRunHostPackCh2_meets
    (get_proc hpl "lhRunHostPackCh2") hCopy
  have hP4 := lhRunHostPackCh4_meets
    (get_proc hpl "lhRunHostPackCh4") hCopy
  have hPFS := lhRunHostPeelFarSlice_meets
    (get_proc hpl "lhRunHostPeelFarSlice") hPF
  have hDA := lhRunHostDoPeelA_meets
    (get_proc hpl "lhRunHostDoPeelA") hP4 hPFS
  have hDR := lhRunHostDoPeelR_meets
    (get_proc hpl "lhRunHostDoPeelR") hP2 hPFS
  have hDN := lhRunHostDoPeelN_meets
    (get_proc hpl "lhRunHostDoPeelN") hPNr
  have hDoPeels := lhRunHostDoPeels_meets
    (get_proc hpl "lhRunHostDoPeels") hDA hDR hDN
  -- Paste.
  have hRange := lcRunRange_meets (w := w)
    (get_proc hpl "lcRunRange")
  have hInit := lhRunHostInitTrack_meets
    (get_proc hpl "lhRunHostInitTrack") hRange
  have hRing := lhRunPasteRing_meets
    (get_proc hpl "lhRunPasteRing") hPer hSP hRemap
  have hPa := lhRunHostPaste_meets
    (get_proc hpl "lhRunHostPaste") hFlags hInit hRing
  have hPS := lhRunHostPasteSlice_meets
    (get_proc hpl "lhRunHostPasteSlice") hPa
  have hDoPaste := lhRunHostDoPaste_meets
    (get_proc hpl "lhRunHostDoPaste") hPS
  -- Emit.
  have hE1 := lhRunHostEmitOne_meets
    (get_proc hpl "lhRunHostEmitOne") hEF
  have hF3 := lhRunHostEmitFar3_meets
    (get_proc hpl "lhRunHostEmitFar3") hE1
  have hNear := lcRunHostEmitNear_meets
    (get_proc hpl "lcRunHostEmitNear") hFL hCopy hEF
  have hND := lhRunHostEmitNearD_meets
    (get_proc hpl "lhRunHostEmitNearD") hNear
  have hCells := lhRunHostEmitCells_meets
    (get_proc hpl "lhRunHostEmitCells") hND hF3
  have hRend := lcRunHostEmitRend_meets
    (get_proc hpl "lcRunHostEmitRend") hBHR
  have hDoEmit := lhRunHostDoEmit_meets
    (get_proc hpl "lhRunHostDoEmit") hCells hRend
  exact ⟨hRS, hDoSkel, hDoPeels, hDoPaste, hDoEmit⟩

/-- For `w` with `2 ^ w ≤ 2`, the pre of `lhRunMainHostSpec` never holds, since it asks for
`hp + lhRunHostSpace idx st + rem < 2 ^ w` and `lhRunHostSpace idx st ≥ 16`. So every procedure
meets the spec. -/
private theorem lhRunMainHostSpec_meets_of_small {w : ℕ} {p : Program} {fn : ℕ} {body : Stmt}
    (hw2 : ¬ 2 < 2 ^ w) (hproc : p.procs[fn]? = some body) :
    Meets w p fn ((lhRunMainHostSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1) := by
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem⟩ args => ?_⟩
  refine Tri.mono_pre Tri.of_bot fun ρ => ?_
  dsimp only [Spec.withCost, lhRunMainHostSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine iSup_le fun hp => ?_
  simp only [mul_assoc]
  rw [mul_left_comm (⌜ρ = argRegs args⌝ : Assn), Assn.pure_mul_le]
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, hHeap⟩
  have h16 : 16 ≤ lhRunHostSpace idx st := by unfold lhRunHostSpace; wr_omega
  wr_omega

/-- **Stage (e) module of the handle letter program.** Assume the entry meets its stage spec
(`LhRunHostEntryMeets`). Then in every placement `idx` of `lhRunHostMod` that agrees, outside its
names, with a placement `idxBase` of `bandLetterHandleMod`, the entry `"lhRunHost"` meets
`lhRunMainHostSpec` with time `lhRunHostCost`. This is the Stage (e) hypothesis `hEM` of
`bandLetterHandleMod_closed`, for `mE := lhRunHostMod` and `eE := "lhRunHost"`.

For `2 < 2 ^ w`, the five calls meet their specs (`lhRunHostMod_calls_meets`), so the entry meets
`lhRunHostSpec` (`LhRunHostEntryMeets`), and then `lhRunMainHostSpec`
(`lhRunHost_meets_main`). For smaller `w`, the pre never holds
(`lhRunMainHostSpec_meets_of_small`). The hypothesis on `"l107ChildCylCore"` is not used: Stage
(e) does not call it. -/
public theorem lhRunHostMod_stage_meets (hEntry : LhRunHostEntryMeets) :
    ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      lhRunHostMod.Placed p idx → bandLetterHandleMod.Placed p idxBase →
      (∀ s, s ∉ lhRunHostMod.names → s ≠ "lhRunHost" → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx "lhRunHost")
        ((lhRunMainHostSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1) := by
  intro w p idx idxBase hpl hbase hagree _
  have hEntryP := get_proc hpl "lhRunHost"
  by_cases hw2 : 2 < 2 ^ w
  · have hA : ∀ s, s ∉ lhRunHostModNames → idx s = idxBase s := fun s hs =>
      hagree s (by rwa [lhRunHostMod_names]) (by rintro rfl; exact hs (by decide))
    obtain ⟨hRS, hDoSkel, hDoPeels, hDoPaste, hDoEmit⟩ :=
      lhRunHostMod_calls_meets hw2 hpl hbase hA
    exact lhRunHost_meets_main
      (hEntry w p _ _ _ _ _ _ hEntryP hRS hDoSkel hDoPeels hDoPaste hDoEmit)
  · exact lhRunMainHostSpec_meets_of_small hw2 hEntryP

end MinorDecomp
