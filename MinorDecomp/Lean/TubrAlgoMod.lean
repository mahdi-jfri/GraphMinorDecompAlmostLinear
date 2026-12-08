module

public import MinorDecomp.Lean.TubrAlgoMain
public import WordRAM.Module
public import WordRAM.Std.Array

import WordRAM.Sep.Tactic
import all MinorDecomp.Lean.SmallAdhesionBfs
import MinorDecomp.Lean.SBDSplitMoveLoop
import MinorDecomp.Lean.SBDReplaceRewireLeaf
import MinorDecomp.Lean.SBDReplaceRewire
import MinorDecomp.Lean.SBDReplaceBfs
import MinorDecomp.Lean.SBDReplaceWrap
import all MinorDecomp.Lean.LocalChipLists
import all MinorDecomp.Lean.LocalChipNext
import all MinorDecomp.Lean.LocalChipInc
import all MinorDecomp.Lean.LocalChipAppend
import all MinorDecomp.Lean.LocalChipRound
import all MinorDecomp.Lean.LocalChipRounds
import all MinorDecomp.Lean.LocalChipViol
import all MinorDecomp.Lean.LocalChipPick
import all MinorDecomp.Lean.LocalChipLeaf
import all MinorDecomp.Lean.LocalChipSecond
import all MinorDecomp.Lean.LocalChipTail
import all MinorDecomp.Lean.LocalChipRec
import all MinorDecomp.Lean.LocalChip
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Lean.TangleUnbrAlgoMainMod
import MinorDecomp.Wram.FastArithHook

/-!
# Self-contained Word-RAM module for Korhonen's Main Lemma 4.7

`tubrMod` bundles `tubrMain` (Korhonen, Main Lemma 4.7, `the:highlevel:tunbrtounbr`)
together with all of its helper procedures:
- hypergraph store primitives (`HGraphStore`, `HGraphDelBd`, `HGraphOpsBase`, `HGraphOpsComplHelpers`),
- dynamic superbranch decomposition primitives (`SBDStore`, `SBDContractHelpers`, `SBDSplit*`,
  `SBDReplace*`, `SmallAdhesionBfs`),
- local chip enumeration (`LocalChip*`, Korhonen Lemma 7.3),
- Korhonen Lemmas 13.10 (`tubrMult`), 13.7 (`tubrSmall`), and 13.11 (`tubrBig`), and
- the three outer sweep phases (`tubrPhaseMult`, `tubrPhaseSmall`, `tubrPhaseBig`).

The only external module dependency is `WordRAM.Std.arrayMod` (for `copy`, used by `lcViol`).

Main results in this file:
- `tubrMod_noRand`: the entire module is deterministic (`NoRand`).
- `tubrMod_meets`: exact deterministic running time `tubrMainCost |E(G)| k r`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

/-! ## The self-contained Word-RAM module `tubrMod` -/

/-- External unexposed helpers (`saBfs` from `SmallAdhesionBfs.lean` and
`lcPow .. lcChip` from `LocalChip*.lean`). -/
def tubrExtMod : WordRAM.Module String :=
  ⟨[("saBfs", fun _ => saBfs),
    ("lcPow", fun _ => lcPow),
    ("lcFindNotIn", fun _ => lcFindNotIn),
    ("lcEmit", fun _ => lcEmit),
    ("lcNext", fun _ => lcNext),
    ("lcMarkList", fun _ => lcMarkList),
    ("lcDeg", fun _ => lcDeg),
    ("lcIncPrefix", fun _ => lcIncPrefix),
    ("lcAppendInc", fun idx => lcAppendInc (idx "lcMarkList")),
    ("lcCount", fun idx => lcCount (idx "lcNext")),
    ("lcArgMax", fun _ => lcArgMax),
    ("lcFilter", fun idx => lcFilter (idx "lcNext")),
    ("lcRounds", fun idx => lcRounds (idx "lcCount") (idx "lcArgMax") (idx "lcFilter")),
    ("lcViol", fun idx =>
      lcViol (idx "hgComputeBd") (idx "hgMarkCompact") (idx "hgClearMarks")
        (idx "copy") (idx "lcRounds")),
    ("lcPick", fun idx => lcPick (idx "lcFindNotIn") (idx "lcEmit")),
    ("lcLeaf", fun idx => lcLeaf (idx "hgComputeBd") (idx "lcViol") (idx "lcPick")),
    ("lcSecond", fun idx =>
      lcSecond (idx "lcDeg") (idx "lcIncPrefix") (idx "lcViol") (idx "lcAppendInc")),
    ("lcTail", fun idx => lcTail (idx "lcSecond") (idx "lcRec")),
    ("lcRec", fun idx => lcRec (idx "lcLeaf") (idx "lcTail") (idx "lcRec")),
    ("lcChip", fun idx => lcChip (idx "lcPow") (idx "lcRec"))]⟩

/-- All exposed procedures of **Korhonen, Main Lemma 4.7** (`tubrMain`, all `tubr*` procedures,
and the dynamic hypergraph / SBD store primitives), depending only on `WordRAM.Std.arrayMod`
and `tubrExtMod`. -/
def tubrMod : WordRAM.Module String :=
  ⟨[ -- Hypergraph store primitives
    ("hgInit", fun _ => hgInit),
    ("hgAddEdge", fun _ => hgAddEdge),
    ("hgAddInc", fun _ => hgAddInc),
    ("hgUnlinkSlot", fun _ => hgUnlinkSlot),
    ("hgDelEdge", fun idx => hgDelEdge (idx "hgUnlinkSlot")),
    ("hgMarkEdge", fun _ => hgMarkEdge),
    ("hgCollectBd", fun _ => hgCollectBd),
    ("hgComputeBd", fun idx => hgComputeBd (idx "hgMarkEdge") (idx "hgCollectBd")),
    ("hgAddIncList", fun idx => hgAddIncList (idx "hgAddInc")),
    ("hgMarkCompact", fun _ => hgMarkCompact),
    ("hgClearMarks", fun _ => hgClearMarks),
    -- Dynamic SBD primitives
    ("sbdInit", fun idx => sbdInit (idx "hgInit")),
    ("sbdUnlinkHalf", fun _ => sbdUnlinkHalf),
    ("sbdLinkHalf", fun _ => sbdLinkHalf),
    ("sbdAddAdhList", fun _ => sbdAddAdhList),
    ("sbdClearGlobMarks", fun _ => sbdClearGlobMarks),
    ("sbdCopyEdgeGlob", fun idx => sbdCopyEdgeGlob (idx "hgAddInc")),
    ("sbdMapGlobList", fun _ => sbdMapGlobList),
    ("sbdCheckParMoved", fun _ => sbdCheckParMoved),
    ("sbdSplitSetupArena", fun idx =>
      sbdSplitSetupArena (idx "hgAddEdge") (idx "hgAddIncList") (idx "sbdCopyEdgeGlob")),
    ("sbdSplitSetup", fun idx =>
      sbdSplitSetup (idx "hgComputeBd") (idx "sbdMapGlobList") (idx "sbdAddAdhList")
        (idx "sbdLinkHalf") (idx "sbdSplitSetupArena")),
    ("sbdSplitMoveLoop", fun idx =>
      sbdSplitMoveLoop (idx "sbdCheckParMoved") (idx "hgAddEdge") (idx "sbdCopyEdgeGlob")
        (idx "sbdUnlinkHalf") (idx "sbdLinkHalf") (idx "hgDelEdge")),
    ("sbdSplitFinalize", fun _ => sbdSplitFinalize),
    ("sbdSplit", fun idx =>
      sbdSplit (idx "sbdSplitSetup") (idx "sbdSplitMoveLoop")
        (idx "sbdClearGlobMarks") (idx "sbdSplitFinalize")),
    ("sbdSplitFamily", fun idx => sbdSplitFamily (idx "sbdSplit")),
    ("sbdCopyVertsOffset", fun _ => sbdCopyVertsOffset),
    ("sbdCopyEdgeShifted", fun idx => sbdCopyEdgeShifted (idx "hgAddEdge") (idx "hgAddInc")),
    ("sbdCopyAdhMapped", fun _ => sbdCopyAdhMapped),
    ("sbdCopyIntNodes", fun _ => sbdCopyIntNodes),
    ("sbdCopyOneIntEdgeMeta", fun idx =>
      sbdCopyOneIntEdgeMeta (idx "sbdCopyAdhMapped") (idx "sbdLinkHalf")),
    ("sbdCopyOneIntEdgeHG", fun idx => sbdCopyOneIntEdgeHG (idx "sbdCopyEdgeShifted")),
    ("sbdCopyOneIntEdge", fun idx =>
      sbdCopyOneIntEdge (idx "sbdCopyOneIntEdgeMeta") (idx "sbdCopyOneIntEdgeHG")),
    ("sbdCopyIntEdges", fun idx => sbdCopyIntEdges (idx "sbdCopyOneIntEdge")),
    ("sbdRewireOneLeaf", fun idx =>
      sbdRewireOneLeaf (idx "sbdCopyEdgeShifted") (idx "hgDelEdge") (idx "sbdLinkHalf")),
    ("sbdRewireLeaves", fun idx => sbdRewireLeaves (idx "sbdRewireOneLeaf")),
    ("sbdSubtreeBfs", fun _ => sbdSubtreeBfs),
    ("sbdDeactPickRoot", fun _ => sbdDeactPickRoot),
    ("sbdRecomputeSubtreePar", fun idx =>
      sbdRecomputeSubtreePar (idx "sbdDeactPickRoot") (idx "sbdSubtreeBfs")),
    ("sbdReplaceCopyVerts", fun idx => sbdReplaceCopyVerts (idx "sbdCopyVertsOffset")),
    ("sbdReplaceCopyNodes", fun idx => sbdReplaceCopyNodes (idx "sbdCopyIntNodes")),
    ("sbdReplaceRecompPar", fun idx => sbdReplaceRecompPar (idx "sbdRecomputeSubtreePar")),
    ("sbdReplaceNode", fun idx =>
      sbdReplaceNode (idx "sbdReplaceCopyVerts") (idx "sbdReplaceCopyNodes")
        (idx "sbdCopyIntEdges") (idx "sbdRewireLeaves") (idx "sbdReplaceRecompPar")),
    -- Sorting, trivial star SBD, and Lemma 13.10 (tubrMult)
    ("tubrInsSort", fun _ => tubrInsSort),
    ("tubrCountPass", fun _ => tubrCountPass),
    ("tubrRadixSort", fun idx => tubrRadixSort (idx "tubrCountPass")),
    ("tubrScanTorso", fun _ => tubrScanTorso),
    ("tubrCopyInc", fun idx => tubrCopyInc (idx "hgAddInc")),
    ("tubrInitStarNodes", fun _ => tubrInitStarNodes),
    ("tubrInitStarEdges", fun _ => tubrInitStarEdges),
    ("tubrClearVMark", fun _ => tubrClearVMark),
    ("tubrLinkStarRoot", fun idx => tubrLinkStarRoot (idx "sbdLinkHalf")),
    ("tubrPopEdges", fun idx =>
      tubrPopEdges (idx "hgAddEdge") (idx "tubrCopyInc") (idx "sbdAddAdhList")),
    ("tubrPopulateTriv", fun idx =>
      tubrPopulateTriv (idx "tubrInitStarNodes") (idx "tubrInitStarEdges")
        (idx "tubrLinkStarRoot") (idx "tubrPopEdges") (idx "tubrClearVMark")),
    ("tubrKeyEq", fun _ => tubrKeyEq),
    ("tubrMakeEdgeKey", fun idx => tubrMakeEdgeKey (idx "tubrInsSort")),
    ("tubrMultKeys", fun idx => tubrMultKeys (idx "tubrMakeEdgeKey")),
    ("tubrScanRunEnd", fun idx => tubrScanRunEnd (idx "tubrKeyEq")),
    ("tubrEmitRun", fun _ => tubrEmitRun),
    ("tubrMultRuns", fun idx => tubrMultRuns (idx "tubrScanRunEnd") (idx "tubrEmitRun")),
    ("tubrMult", fun idx =>
      tubrMult (idx "tubrMultKeys") (idx "tubrRadixSort")
        (idx "tubrMultRuns") (idx "sbdSplitFamily")),
    -- Internal connectivity and Lemma 13.7 (tubrSmall)
    ("tubrMarkArr", fun _ => tubrMarkArr),
    ("tubrBfsScanVert", fun _ => tubrBfsScanVert),
    ("tubrBfsExpandEdge", fun idx => tubrBfsExpandEdge (idx "tubrBfsScanVert")),
    ("tubrCheckIntConn", fun idx =>
      tubrCheckIntConn (idx "hgComputeBd") (idx "tubrMarkArr") (idx "tubrBfsExpandEdge")),
    ("tubrAllLtSize", fun _ => tubrAllLtSize),
    ("tubrWritePrechip", fun idx => tubrWritePrechip (idx "tubrInsSort")),
    ("tubrSmallFilter", fun idx =>
      tubrSmallFilter (idx "tubrAllLtSize") (idx "tubrCheckIntConn") (idx "tubrWritePrechip")),
    ("tubrSmallEnum", fun idx => tubrSmallEnum (idx "lcChip") (idx "tubrSmallFilter")),
    ("tubrCheckDisj", fun _ => tubrCheckDisj),
    ("tubrCopySlice", fun _ => tubrCopySlice),
    ("tubrMarkEdgeVerts", fun _ => tubrMarkEdgeVerts),
    ("tubrAccumPrechip", fun idx => tubrAccumPrechip (idx "tubrMarkEdgeVerts")),
    ("tubrPackRun", fun idx =>
      tubrPackRun (idx "tubrCheckDisj") (idx "tubrMarkArr")
        (idx "tubrCopySlice") (idx "tubrAccumPrechip")),
    ("tubrSmallPack", fun idx =>
      tubrSmallPack (idx "tubrRadixSort") (idx "tubrScanRunEnd")
        (idx "tubrPackRun") (idx "tubrMarkArr")),
    ("tubrSmall", fun idx =>
      tubrSmall (idx "tubrSmallEnum") (idx "tubrSmallPack") (idx "sbdSplitFamily")),
    -- Lemma 13.11 (tubrBig)
    ("tubrAnyGeSize", fun _ => tubrAnyGeSize),
    ("tubrExtractInc", fun _ => tubrExtractInc),
    ("tubrBigScan", fun idx =>
      tubrBigScan (idx "tubrAnyGeSize") (idx "tubrCheckIntConn") (idx "tubrCopySlice")),
    ("tubrBigFind", fun idx =>
      tubrBigFind (idx "lcChip") (idx "tubrBigScan") (idx "tubrExtractInc")),
    ("tubrMapArr", fun _ => tubrMapArr),
    ("tubrAddVerts", fun idx => tubrAddVerts (idx "hgAddInc")),
    ("tubrDelEdges", fun idx => tubrDelEdges (idx "hgDelEdge")),
    ("tubrInitH0", fun idx =>
      tubrInitH0 (idx "tubrExtractInc") (idx "hgAddEdge") (idx "tubrAddVerts")),
    ("tubrBigSplitStep", fun idx =>
      tubrBigSplitStep (idx "tubrMapArr") (idx "sbdSplit") (idx "tubrDelEdges")
        (idx "hgAddEdge") (idx "tubrAddVerts")),
    ("tubrBig", fun idx =>
      tubrBig (idx "tubrInitH0") (idx "tubrBigFind") (idx "tubrBigSplitStep")),
    -- Outer sweep helpers, phases A/B/C, and Main Lemma 4.7 driver
    ("tubrResetVMark", fun _ => tubrResetVMark),
    ("tubrChipS", fun idx => tubrChipS (idx "lcPow")),
    ("tubrChipH", fun idx => tubrChipH (idx "lcPow")),
    ("tubrLiftVertsSafe", fun _ => tubrLiftVertsSafe),
    ("tubrSwapGMark", fun _ => tubrSwapGMark),
    ("tubrRunBfs", fun idx => tubrRunBfs (idx "saBfs")),
    ("tubrRefineMult", fun idx =>
      tubrRefineMult (idx "sbdInit") (idx "tubrPopulateTriv") (idx "tubrMult")),
    ("tubrRefineSmall", fun idx =>
      tubrRefineSmall (idx "sbdInit") (idx "tubrPopulateTriv") (idx "tubrSmall")),
    ("tubrRefineBig", fun idx =>
      tubrRefineBig (idx "sbdInit") (idx "hgInit") (idx "tubrPopulateTriv") (idx "tubrBig")),
    ("tubrPhaseMult", fun idx =>
      tubrPhaseSweep (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark")
        (idx "tubrRefineMult") (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")),
    ("tubrPhaseSmall", fun idx =>
      tubrPhaseSweep (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark")
        (idx "tubrRefineSmall") (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")),
    ("tubrPhaseBig", fun idx =>
      tubrPhaseSweep (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark")
        (idx "tubrRefineBig") (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")),
    ("tubrMax", fun _ => tubrMax),
    ("tubrMain", fun idx =>
      tubrMain (idx "tubrMax") (idx "tubrChipS") (idx "tubrChipH")
        (idx "tubrPhaseMult") (idx "tubrPhaseSmall") (idx "tubrPhaseBig"))]⟩

theorem tubrExtMod_noRand : tubrExtMod.NoRand := by
  unfold tubrExtMod
  wram_no_rand

theorem tubrMod_noRand : tubrMod.NoRand := by
  unfold tubrMod
  wram_no_rand

/-! ## Module correctness and running-time theorems -/

set_option maxHeartbeats 1600000 in
/-- **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)** (module theorem, exact cost):
in every program placing `arrayMod` and `tubrMod`, `tubrMain` meets `tubrMainSpec` in deterministic
time `tubrMainCost |E(G)| k r`. -/
theorem tubrMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hext : tubrExtMod.Placed p idx) (hp : tubrMod.Placed p idx) :
    Meets w p (idx "tubrMain") ((tubrMainSpec w).withCost fun I _ =>
      tubrMainCost I.G.edges.card I.k I.r) := by
  have hcopy := Wram.arrayMod_copy_meets (w := w) harr
  -- Hypergraph primitives
  have hHgInit := hgInit_meets (w := w) (get_proc hp "hgInit")
  have hHgAddE := hgAddEdge_meets (w := w) (get_proc hp "hgAddEdge")
  have hHgAddI := hgAddInc_meets (w := w) (get_proc hp "hgAddInc")
  have hHgAddI180 := hgAddInc_meets_180 (w := w) (get_proc hp "hgAddInc")
  have hHgUnl := hgUnlinkSlot_meets (w := w) (get_proc hp "hgUnlinkSlot")
  have hHgDel := hgDelEdge_meets (get_proc hp "hgDelEdge") hHgUnl
  have hHgMkE := hgMarkEdge_meets (w := w) (get_proc hp "hgMarkEdge")
  have hHgCol := hgCollectBd_meets (w := w) (get_proc hp "hgCollectBd")
  have hHgBd := hgComputeBd_meets (get_proc hp "hgComputeBd") hHgMkE hHgCol
  have hHgAddL := hgAddIncList_meets (get_proc hp "hgAddIncList") hHgAddI
  have hHgMkC := hgMarkCompact_meets (w := w) (get_proc hp "hgMarkCompact")
  have hHgClr := hgClearMarks_meets (w := w) (get_proc hp "hgClearMarks")
  -- Dynamic SBD primitives
  have hSbdInit := sbdInit_meets (get_proc hp "sbdInit") hHgInit
  have hSbdUnl := sbdUnlinkHalf_meets (w := w) (get_proc hp "sbdUnlinkHalf")
  have hSbdLnk := sbdLinkHalf_meets (w := w) (get_proc hp "sbdLinkHalf")
  have hSbdLnk60 := sbdLinkHalf_meets_60 (w := w) (get_proc hp "sbdLinkHalf")
  have hSbdAdh := sbdAddAdhList_meets (w := w) (get_proc hp "sbdAddAdhList")
  have hSaBfs := SBDState.saBfs_meets (w := w) (get_proc hext "saBfs")
  have hSbdClrG := sbdClearGlobMarks_meets (w := w) (get_proc hp "sbdClearGlobMarks")
  have hSbdCopyG := sbdCopyEdgeGlob_meets (get_proc hp "sbdCopyEdgeGlob") hHgAddI
  have hSbdMapG := sbdMapGlobList_meets (w := w) (get_proc hp "sbdMapGlobList")
  have hSbdChkP := sbdCheckParMoved_meets (w := w) (get_proc hp "sbdCheckParMoved")
  have hSpArena := sbdSplitSetupArena_meets (get_proc hp "sbdSplitSetupArena") hHgAddE hHgAddL hSbdCopyG
  have hSpSetup := sbdSplitSetup_meets (get_proc hp "sbdSplitSetup") hHgBd hSbdMapG hSbdAdh hSbdLnk hSpArena
  have hSpMove := sbdSplitMoveLoop_meets (get_proc hp "sbdSplitMoveLoop")
    hSbdChkP hHgAddE hSbdCopyG hSbdUnl hSbdLnk hHgDel
  have hSpFin := sbdSplitFinalize_meets (w := w) (get_proc hp "sbdSplitFinalize")
  have hSplit := sbdSplit_meets (get_proc hp "sbdSplit") hSpSetup hSpMove hSbdClrG hSpFin
  have hSplitFam := sbdSplitFamily_meets (get_proc hp "sbdSplitFamily") hSplit
  have hRepCV0 := sbdCopyVertsOffset_meets (w := w) (get_proc hp "sbdCopyVertsOffset")
  have hRepCE0 := sbdCopyEdgeShifted_meets (get_proc hp "sbdCopyEdgeShifted") hHgAddE hHgAddI180
  have hRepAdh := sbdCopyAdhMapped_meets (w := w) (get_proc hp "sbdCopyAdhMapped")
  have hRepCN0 := sbdCopyIntNodes_meets (w := w) (get_proc hp "sbdCopyIntNodes")
  have hRepOneM := sbdCopyOneIntEdgeMeta_meets (get_proc hp "sbdCopyOneIntEdgeMeta") hRepAdh hSbdLnk60
  have hRepOneH := sbdCopyOneIntEdgeHG_meets (get_proc hp "sbdCopyOneIntEdgeHG") hRepCE0
  have hRepOne := sbdCopyOneIntEdge_meets (get_proc hp "sbdCopyOneIntEdge") hRepOneM hRepOneH
  have hRepEdges := sbdCopyIntEdges_meets (get_proc hp "sbdCopyIntEdges") hRepOne
  have hRepRew1 := sbdRewireOneLeaf_meets (get_proc hp "sbdRewireOneLeaf") hRepCE0 hHgDel hSbdLnk60
  have hRepRew := sbdRewireLeaves_meets (get_proc hp "sbdRewireLeaves") hRepRew1
  have hRepBfs := sbdSubtreeBfs_meets (w := w) (get_proc hp "sbdSubtreeBfs")
  have hRepPick := sbdDeactPickRoot_meets (w := w) (get_proc hp "sbdDeactPickRoot")
  have hRepPar0 := sbdRecomputeSubtreePar_meets (get_proc hp "sbdRecomputeSubtreePar") hRepPick hRepBfs
  have hRepCV := sbdReplaceCopyVerts_meets (get_proc hp "sbdReplaceCopyVerts") hRepCV0
  have hRepCN := sbdReplaceCopyNodes_meets (get_proc hp "sbdReplaceCopyNodes") hRepCN0
  have hRepPar := sbdReplaceRecompPar_meets (get_proc hp "sbdReplaceRecompPar") hRepPar0
  have hRepNode := sbdReplaceNode_meets (get_proc hp "sbdReplaceNode")
    hRepCV hRepCN hRepEdges hRepRew hRepPar
  -- Local chip enumeration (Korhonen Lemma 7.3)
  have hLcPow := lcPow_meets (w := w) (get_proc hext "lcPow")
  have hLcFni := lcFindNotIn_meets (w := w) (get_proc hext "lcFindNotIn")
  have hLcEmit := lcEmit_meets (w := w) (get_proc hext "lcEmit")
  have hLcNext := lcNext_meets (w := w) (get_proc hext "lcNext")
  have hLcMkL := lcMarkList_meets (w := w) (get_proc hext "lcMarkList")
  have hLcDeg := lcDeg_meets (w := w) (get_proc hext "lcDeg")
  have hLcPref := lcIncPrefix_meets (w := w) (get_proc hext "lcIncPrefix")
  have hLcApp := lcAppendInc_meets (get_proc hext "lcAppendInc") hLcMkL
  have hLcCnt := lcCount_meets (get_proc hext "lcCount") hLcNext
  have hLcArg := lcArgMax_meets (w := w) (get_proc hext "lcArgMax")
  have hLcFlt := lcFilter_meets (get_proc hext "lcFilter") hLcNext
  have hLcRds := lcRounds_meets (get_proc hext "lcRounds") hLcCnt hLcArg hLcFlt
  have hLcViol := lcViol_meets (get_proc hext "lcViol") hHgBd hHgMkC hHgClr hcopy hLcRds
  have hLcPick := lcPick_meets (get_proc hext "lcPick") hLcFni hLcEmit
  have hLcLeaf := lcLeaf_meets (get_proc hext "lcLeaf") hHgBd hLcViol hLcPick
  have hLcSec := lcSecond_meets (get_proc hext "lcSecond") hLcDeg hLcPref hLcViol hLcApp
  have hLcRec := lcRec_meets (get_proc hext "lcRec") (get_proc hext "lcTail") hLcLeaf hLcSec
  have hLcChip := lcChip_meets (get_proc hext "lcChip") hLcPow hLcRec
  -- Sorting, trivial star SBD, and Lemma 13.10 (tubrMult)
  have hIns := tubrInsSort_meets (w := w) (get_proc hp "tubrInsSort")
  have hCntP := tubrCountPass_meets (w := w) (get_proc hp "tubrCountPass")
  have hRadix := tubrRadixSort_meets (get_proc hp "tubrRadixSort") hCntP
  have hScan := tubrScanTorso_meets (w := w) (get_proc hp "tubrScanTorso")
  have hCopyI := tubrCopyInc_meets (get_proc hp "tubrCopyInc") hHgAddI
  have hInitN := tubrInitStarNodes_meets (w := w) (get_proc hp "tubrInitStarNodes")
  have hInitE := tubrInitStarEdges_meets (w := w) (get_proc hp "tubrInitStarEdges")
  have hClrVM := tubrClearVMark_meets (w := w) (get_proc hp "tubrClearVMark")
  have hLnkR := tubrLinkStarRoot_meets (get_proc hp "tubrLinkStarRoot") hSbdLnk
  have hPopE := tubrPopEdges_meets (get_proc hp "tubrPopEdges") hHgAddE hCopyI hSbdAdh
  have hPopTriv := tubrPopulateTriv_meets (get_proc hp "tubrPopulateTriv")
    hInitN hInitE hLnkR hPopE hClrVM
  have hKeyEq := tubrKeyEq_meets (w := w) (get_proc hp "tubrKeyEq")
  have hMkKey := tubrMakeEdgeKey_meets (get_proc hp "tubrMakeEdgeKey") hIns
  have hMKeys := tubrMultKeys_meets (get_proc hp "tubrMultKeys") hMkKey
  have hScanR := tubrScanRunEnd_meets (get_proc hp "tubrScanRunEnd") hKeyEq
  have hEmitR := tubrEmitRun_meets (w := w) (get_proc hp "tubrEmitRun")
  have hMRuns := tubrMultRuns_meets (get_proc hp "tubrMultRuns") hScanR hEmitR
  have hMult := tubrMult_meets (get_proc hp "tubrMult") hMKeys hRadix hMRuns hSplitFam
  -- Internal connectivity and Lemma 13.7 (tubrSmall)
  have hMkArr := tubrMarkArr_meets (w := w) (get_proc hp "tubrMarkArr")
  have hBfsSV := tubrBfsScanVert_meets (w := w) (get_proc hp "tubrBfsScanVert")
  have hBfsEE := tubrBfsExpandEdge_meets (get_proc hp "tubrBfsExpandEdge") hBfsSV
  have hChkIC := tubrCheckIntConn_meets (get_proc hp "tubrCheckIntConn") hHgBd hMkArr hBfsEE
  have hAllLt := tubrAllLtSize_meets (w := w) (get_proc hp "tubrAllLtSize")
  have hWrPc := tubrWritePrechip_meets (get_proc hp "tubrWritePrechip") hIns
  have hSmFlt := tubrSmallFilter_meets (get_proc hp "tubrSmallFilter") hAllLt hChkIC hWrPc
  have hSmEnum := tubrSmallEnum_meets (get_proc hp "tubrSmallEnum") hLcChip hSmFlt
  have hChkD := tubrCheckDisj_meets (w := w) (get_proc hp "tubrCheckDisj")
  have hCpySl := tubrCopySlice_meets (w := w) (get_proc hp "tubrCopySlice")
  have hMkEV := tubrMarkEdgeVerts_meets (w := w) (get_proc hp "tubrMarkEdgeVerts")
  have hAccum := tubrAccumPrechip_meets (get_proc hp "tubrAccumPrechip") hMkEV
  have hPackR := tubrPackRun_meets (get_proc hp "tubrPackRun") hChkD hMkArr hCpySl hAccum
  have hSmPack := tubrSmallPack_meets (get_proc hp "tubrSmallPack")
    hRadix (hScanR.withCost_mono fun _ _ => by wr_omega) hPackR hMkArr
  have hSmall := tubrSmall_meets (get_proc hp "tubrSmall") hSmEnum hSmPack hSplitFam
  -- Lemma 13.11 (tubrBig)
  have hAnyGe := tubrAnyGeSize_meets (w := w) (get_proc hp "tubrAnyGeSize")
  have hExtI := tubrExtractInc_meets (w := w) (get_proc hp "tubrExtractInc")
  have hBgScan := tubrBigScan_meets (get_proc hp "tubrBigScan") hAnyGe hChkIC hCpySl
  have hBgFind := tubrBigFind_meets (get_proc hp "tubrBigFind") hLcChip hBgScan hExtI
  have hMapA := tubrMapArr_meets (w := w) (get_proc hp "tubrMapArr")
  have hAddV := tubrAddVerts_meets (get_proc hp "tubrAddVerts") hHgAddI
  have hDelE := tubrDelEdges_meets (get_proc hp "tubrDelEdges") hHgDel
  have hInitH0 := tubrInitH0_meets (get_proc hp "tubrInitH0") hExtI hHgAddE hAddV
  have hBgStep := tubrBigSplitStep_meets (get_proc hp "tubrBigSplitStep")
    hMapA hSplit hDelE hHgAddE hAddV
  have hBig := tubrBig_meets (get_proc hp "tubrBig") hInitH0 hBgFind hBgStep
  -- Outer sweep helpers, phases A/B/C, and Main Lemma 4.7 driver
  have hRstVM := tubrResetVMark_meets (w := w) (get_proc hp "tubrResetVMark")
  have hChipS := tubrChipS_meets (get_proc hp "tubrChipS") hLcPow
  have hChipH := tubrChipH_meets (get_proc hp "tubrChipH") hLcPow
  have hLift := tubrLiftVertsSafe_meets (w := w) (get_proc hp "tubrLiftVertsSafe")
  have hSwap := tubrSwapGMark_meets (w := w) (get_proc hp "tubrSwapGMark")
  have hRunBfs := tubrRunBfs_meets (get_proc hp "tubrRunBfs") hSaBfs
  have hRefM := tubrRefineMult_meets (get_proc hp "tubrRefineMult") hSbdInit hPopTriv hMult
  have hRefS := tubrRefineSmall_meets (get_proc hp "tubrRefineSmall") hSbdInit hPopTriv hSmall
  have hRefB := tubrRefineBig_meets (get_proc hp "tubrRefineBig") hSbdInit hHgInit hPopTriv hBig
  have hPhM := tubrPhaseMult_meets (get_proc hp "tubrPhaseMult")
    hRunBfs hScan hRstVM hRefM hLift hSwap hRepNode
  have hPhS := tubrPhaseSmall_meets (get_proc hp "tubrPhaseSmall")
    hRunBfs hScan hRstVM hRefS hLift hSwap hRepNode
  have hPhB := tubrPhaseBig_meets (get_proc hp "tubrPhaseBig")
    hRunBfs hScan hRstVM hRefB hLift hSwap hRepNode
  have hMax := tubrMax_meets (w := w) (get_proc hp "tubrMax")
  exact tubrMain_meets (get_proc hp "tubrMain") hMax hChipS hChipH hPhM hPhS hPhB

end MinorDecomp
