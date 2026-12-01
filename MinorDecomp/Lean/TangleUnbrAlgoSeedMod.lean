module

public import MinorDecomp.Lean.TangleUnbrAlgoSeed
public import MinorDecomp.Lean.TangleUnbrAlgoSeedScan
public import MinorDecomp.Lean.TangleUnbrAlgoScan
public import MinorDecomp.Lean.TangleUnbrAlgoRunCandidate
public import MinorDecomp.Lean.TangleUnbrAlgoTestAll
public import MinorDecomp.Lean.TangleUnbrAlgoMainTest
public import MinorDecomp.Lean.TangleUnbrAlgoOneMain
public import MinorDecomp.Lean.TangleUnbrAlgoLinked
public import MinorDecomp.Lean.TangleUnbrAlgoGeometry
public import MinorDecomp.Lean.TangleUnbrAlgoConnected
public import MinorDecomp.Lean.TangleUnbrAlgoPair
public import MinorDecomp.Lean.LocalChip
public import MinorDecomp.Lean.LocalChipRec
public import MinorDecomp.Lean.LocalChipLeaf
public import MinorDecomp.Lean.LocalChipSecond
public import MinorDecomp.Lean.LocalChipTail
public import MinorDecomp.Lean.LocalChipPick
public import MinorDecomp.Lean.LocalChipAppend
public import MinorDecomp.Lean.LocalChipViol
public import MinorDecomp.Lean.LocalChipRounds
public import MinorDecomp.Lean.LocalChipRound
public import MinorDecomp.Lean.LocalChipNext
public import MinorDecomp.Lean.LocalChipLists
public import MinorDecomp.Lean.LocalChipInc
public import MinorDecomp.Lean.LocalKWL
public import MinorDecomp.Lean.LocalKWLLoop
public import MinorDecomp.Lean.LocalKWLGuess
public import MinorDecomp.Lean.LocalKWLRun
public import MinorDecomp.Lean.LocalKWLScan
public import MinorDecomp.Lean.LocalKWLOne
public import MinorDecomp.Lean.LocalKWLCheck
public import MinorDecomp.Lean.LocalKWLCollect
public import MinorDecomp.Lean.LocalKWLWalk
public import MinorDecomp.Lean.LocalKWLSel
public import MinorDecomp.Lean.LocalSearchWl
public import MinorDecomp.Lean.LocalSearchWlLoop
public import MinorDecomp.Lean.LocalSearchWlRow
public import MinorDecomp.Lean.LocalSearchCore
public import MinorDecomp.Lean.LocalSearchLoop
public import MinorDecomp.Lean.LocalSearchTry
public import MinorDecomp.Lean.LocalSearchMarks
public import MinorDecomp.Lean.LocalSearchOdo
public import MinorDecomp.Lean.LocalSearchSide
public import MinorDecomp.Lean.LocalSearchFlags
public import MinorDecomp.Lean.LocalSearchPrep
public import MinorDecomp.Lean.LocalSearchPrimal
public import MinorDecomp.Lean.LocalSearchEmit
public import MinorDecomp.Lean.LocalSearchBdIdx
public import MinorDecomp.Lean.HGraphOps
public import MinorDecomp.Flow.ProgramDefs
public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Wram.Components
public import WordRAM.Std.Array
public import WordRAM.Std.Stack
import MinorDecomp.Flow.MainProof
import all MinorDecomp.Lean.LocalChip
import all MinorDecomp.Lean.LocalChipRec
import all MinorDecomp.Lean.LocalChipLeaf
import all MinorDecomp.Lean.LocalChipSecond
import all MinorDecomp.Lean.LocalChipTail
import all MinorDecomp.Lean.LocalChipPick
import all MinorDecomp.Lean.LocalChipAppend
import all MinorDecomp.Lean.LocalChipViol
import all MinorDecomp.Lean.LocalChipRounds
import all MinorDecomp.Lean.LocalChipRound
import all MinorDecomp.Lean.LocalChipNext
import all MinorDecomp.Lean.LocalChipLists
import all MinorDecomp.Lean.LocalChipInc
import all MinorDecomp.Lean.LocalKWL
import all MinorDecomp.Lean.LocalKWLLoop
import all MinorDecomp.Lean.LocalKWLGuess
import all MinorDecomp.Lean.LocalKWLRun
import all MinorDecomp.Lean.LocalKWLScan
import all MinorDecomp.Lean.LocalKWLOne
import all MinorDecomp.Lean.LocalKWLCheck
import all MinorDecomp.Lean.LocalKWLCollect
import all MinorDecomp.Lean.LocalKWLWalk
import all MinorDecomp.Lean.LocalKWLSel
import all MinorDecomp.Lean.LocalSearchWl
import all MinorDecomp.Lean.LocalSearchWlLoop
import all MinorDecomp.Lean.LocalSearchWlRow
import all MinorDecomp.Lean.LocalSearchCore
import all MinorDecomp.Lean.LocalSearchLoop
import all MinorDecomp.Lean.LocalSearchTry
import all MinorDecomp.Lean.LocalSearchMarks
import all MinorDecomp.Lean.LocalSearchOdo
import all MinorDecomp.Lean.LocalSearchSide
import all MinorDecomp.Lean.LocalSearchFlags
import all MinorDecomp.Lean.LocalSearchPrep
import all MinorDecomp.Lean.LocalSearchPrimal
import all MinorDecomp.Lean.LocalSearchEmit
import all MinorDecomp.Lean.LocalSearchBdIdx
import all MinorDecomp.Lean.TangleUnbrAlgoSeedDefs
import all MinorDecomp.Lean.TangleUnbrAlgoSeedScan
import all MinorDecomp.Lean.TangleUnbrAlgoScan
import all MinorDecomp.Lean.TangleUnbrAlgoRunCandidate
import all MinorDecomp.Lean.TangleUnbrAlgoTestAll
import all MinorDecomp.Lean.TangleUnbrAlgoMainTest
import all MinorDecomp.Lean.TangleUnbrAlgoOneMain
import all MinorDecomp.Lean.TangleUnbrAlgoLinked
import all MinorDecomp.Lean.TangleUnbrAlgoGeometry
import all MinorDecomp.Lean.TangleUnbrAlgoConnected
import all MinorDecomp.Lean.TangleUnbrAlgoPair

/-!
# Linked deterministic module for Lemma 11.2 and Claim 2 of Lemma 11.4 (`connChipSeedMod`)

Links all 62 procedures of Korhonen's Lemmas 7.2 (`lsWl`), 7.3 (`lcChip`), 7.4 (`kwMain`),
11.2 (`connChipTestAll`), and Claim 2 of Lemma 11.4 (`connChipSeed`) in a single deterministic
`Module String` (`connChipSeedMod`), sharing `arrayMod`, `stackMod`, `Wram.incMod`,
`Wram.compMod`, `Flow.flowMod`, and `hgOpsMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- All procedures for Lemmas 7.2, 7.3, 7.4, 11.2, and Claim 2 of Lemma 11.4, linked by name. -/
def connChipSeedMod : Module String :=
  ⟨[("lcPow", fun _ => lcPow),
    ("lcFindNotIn", fun _ => lcFindNotIn),
    ("lcEmit", fun _ => lcEmit),
    ("lcPick", fun idx => lcPick (idx "lcFindNotIn") (idx "lcEmit")),
    ("lcMarkList", fun _ => lcMarkList),
    ("lcDeg", fun _ => lcDeg),
    ("lcIncPrefix", fun _ => lcIncPrefix),
    ("lcAppendInc", fun idx => lcAppendInc (idx "lcMarkList")),
    ("lcNext", fun _ => lcNext),
    ("lcCount", fun idx => lcCount (idx "lcNext")),
    ("lcArgMax", fun _ => lcArgMax),
    ("lcFilter", fun idx => lcFilter (idx "lcNext")),
    ("lcRounds", fun idx => lcRounds (idx "lcCount") (idx "lcArgMax") (idx "lcFilter")),
    ("lcViol", fun idx => lcViol (idx "hgComputeBd") (idx "hgMarkCompact") (idx "hgClearMarks")
      (idx "copy") (idx "lcRounds")),
    ("lcLeaf", fun idx => lcLeaf (idx "hgComputeBd") (idx "lcViol") (idx "lcPick")),
    ("lcSecond", fun idx => lcSecond (idx "lcDeg") (idx "lcIncPrefix") (idx "lcViol")
      (idx "lcAppendInc")),
    ("lcTail", fun idx => lcTail (idx "lcSecond") (idx "lcRec")),
    ("lcRec", fun idx => lcRec (idx "lcLeaf") (idx "lcTail") (idx "lcRec")),
    ("lcChip", fun idx => lcChip (idx "lcPow") (idx "lcRec")),
    ("lsEmitRow", fun _ => lsEmitRow),
    ("lsEmitClique", fun idx => lsEmitClique (idx "lsEmitRow")),
    ("lsPrimal", fun idx => lsPrimal (idx "hgComputeBd") (idx "hgMarkCompact")
      (idx "lsEmitClique") (idx "incBuild")),
    ("lsBdIdx", fun _ => lsBdIdx),
    ("lsPrep", fun idx => lsPrep (idx "lsPrimal") (idx "lsBdIdx")),
    ("lsOdoNext", fun _ => lsOdoNext),
    ("lsSetMarks", fun idx => lsSetMarks (idx "fill")),
    ("lsTrySplit", fun idx => lsTrySplit (idx "lsSetMarks") (idx "disjointPaths") (idx "fill")),
    ("lsSearch", fun idx => lsSearch (idx "lsTrySplit") (idx "lsOdoNext") (idx "fill")),
    ("lsMarkSide", fun _ => lsMarkSide),
    ("lsEdgeInside", fun _ => lsEdgeInside),
    ("lsFlags", fun idx => lsFlags (idx "lsEdgeInside")),
    ("lsBipCore", fun idx => lsBipCore (idx "lsSearch") (idx "lsMarkSide") (idx "lsFlags")
      (idx "fill")),
    ("lsWlRow", fun idx => lsWlRow (idx "lsBipCore")),
    ("lsWlLoop", fun idx => lsWlLoop (idx "lsWlRow")),
    ("lsWl", fun idx => lsWl (idx "lsPrep") (idx "lsWlLoop") (idx "hgClearMarks")),
    ("kwSel", fun _ => kwSel),
    ("kwWalk", fun _ => kwWalk),
    ("kwStep", fun idx => kwStep (idx "kwWalk") (idx "lcMarkList")),
    ("kwCollect", fun idx => kwCollect (idx "kwStep") (idx "lcMarkList")),
    ("kwDisj", fun _ => kwDisj),
    ("kwCheck", fun idx => kwCheck (idx "kwDisj") (idx "hgComputeBd")),
    ("kwOne", fun idx => kwOne (idx "copy") (idx "kwCheck")),
    ("kwScan", fun idx => kwScan (idx "kwOne")),
    ("kwRun", fun idx => kwRun (idx "lcChip") (idx "kwScan")),
    ("kwGuess", fun idx => kwGuess (idx "kwSel") (idx "kwCollect") (idx "lcViol") (idx "kwRun")),
    ("kwLoop", fun idx => kwLoop (idx "fill") (idx "kwGuess") (idx "lsOdoNext")),
    ("kwMain", fun idx => kwMain (idx "hgComputeBd") (idx "lcMarkList") (idx "lcPow")
      (idx "kwLoop")),
    ("connChipSizes", fun _ => connChipSizes),
    ("connChipLabels", fun _ => connChipLabels),
    ("connChipConnected", fun idx => connChipConnected (idx "hgInternalComps")
      (idx "connChipLabels")),
    ("connChipGeometry", fun idx => connChipGeometry (idx "hgComputeBd") (idx "connChipSizes")
      (idx "connChipConnected")),
    ("connChipSmallSizes", fun _ => connChipSmallSizes),
    ("connChipSmallStore", fun idx => connChipSmallStore (idx "connChipSmallSizes")),
    ("connChipOne", fun idx => connChipOne (idx "connChipSmallStore") (idx "connChipGeometry")),
    ("connChipLinked", fun idx => connChipLinked (idx "kwMain") (idx "lsWl")),
    ("connChipTest", fun idx => connChipTest (idx "connChipGeometry") (idx "connChipLinked")),
    ("connChipTestAll", fun idx => connChipTestAll (idx "connChipOne") (idx "connChipTest")),
    ("connChipRunCandidate", fun idx => connChipRunCandidate (idx "copySlice")
      (idx "connChipTestAll")),
    ("connChipViolatorPair", fun idx => connChipViolatorPair (idx "copySlice")),
    ("connChipScan", fun idx => connChipScan (idx "connChipScan") (idx "connChipRunCandidate")
      (idx "connChipViolatorPair")),
    ("connChipSeedScan", fun idx => connChipSeedScan (idx "connChipScan")),
    ("connChipSeed", fun idx => connChipSeed (idx "lcChip") (idx "connChipSeedScan")
      (idx "connChipViolatorPair"))]⟩

theorem connChipSeedMod_noRand : connChipSeedMod.NoRand := by
  wram_no_rand

private lemma seed_lcChip_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hhg : hgOpsMod.Placed p idx)
    (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "lcChip") ((lcChipSpec w).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p) ∧
    Meets w p (idx "lcViol") ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by simp [arrayMod]))
  have hmk := hgMarkEdge_meets (w := w) (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have hcb := hgCollectBd_meets (w := w) (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have hbd := hgComputeBd_meets (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) hmk hcb
  have hmc := hgMarkCompact_meets (w := w) (hhg.get (n := "hgMarkCompact") (by unfold hgOpsMod; wram_module_mem))
  have hcl := hgClearMarks_meets (w := w) (hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem))
  have hpow := lcPow_meets (w := w) (hp.get (n := "lcPow") (by unfold connChipSeedMod; wram_module_mem))
  have hfind := lcFindNotIn_meets (w := w) (hp.get (n := "lcFindNotIn") (by unfold connChipSeedMod; wram_module_mem))
  have hemit := lcEmit_meets (w := w) (hp.get (n := "lcEmit") (by unfold connChipSeedMod; wram_module_mem))
  have hpick := lcPick_meets (hp.get (n := "lcPick") (by unfold connChipSeedMod; wram_module_mem)) hfind hemit
  have hml := lcMarkList_meets (w := w) (hp.get (n := "lcMarkList") (by unfold connChipSeedMod; wram_module_mem))
  have hdeg := lcDeg_meets (w := w) (hp.get (n := "lcDeg") (by unfold connChipSeedMod; wram_module_mem))
  have hpref := lcIncPrefix_meets (w := w) (hp.get (n := "lcIncPrefix") (by unfold connChipSeedMod; wram_module_mem))
  have happ := lcAppendInc_meets (hp.get (n := "lcAppendInc") (by unfold connChipSeedMod; wram_module_mem)) hml
  have hnxt := lcNext_meets (w := w) (hp.get (n := "lcNext") (by unfold connChipSeedMod; wram_module_mem))
  have hcnt := lcCount_meets (hp.get (n := "lcCount") (by unfold connChipSeedMod; wram_module_mem)) hnxt
  have harg := lcArgMax_meets (w := w) (hp.get (n := "lcArgMax") (by unfold connChipSeedMod; wram_module_mem))
  have hflt := lcFilter_meets (hp.get (n := "lcFilter") (by unfold connChipSeedMod; wram_module_mem)) hnxt
  have hrnd := lcRounds_meets (hp.get (n := "lcRounds") (by unfold connChipSeedMod; wram_module_mem)) hcnt harg hflt
  have hviol := lcViol_meets (hp.get (n := "lcViol") (by unfold connChipSeedMod; wram_module_mem)) hbd hmc hcl hcopy hrnd
  have hleaf := lcLeaf_meets (hp.get (n := "lcLeaf") (by unfold connChipSeedMod; wram_module_mem)) hbd hviol hpick
  have hsec := lcSecond_meets (hp.get (n := "lcSecond") (by unfold connChipSeedMod; wram_module_mem)) hdeg hpref hviol happ
  have hrec := lcRec_meets (hp.get (n := "lcRec") (by unfold connChipSeedMod; wram_module_mem))
    (hp.get (n := "lcTail") (by unfold connChipSeedMod; wram_module_mem)) hleaf hsec
  exact ⟨lcChip_meets (hp.get (n := "lcChip") (by unfold connChipSeedMod; wram_module_mem)) hpow hrec, hviol⟩

private lemma seed_lsWl_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : MinorDecomp.Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hhg : hgOpsMod.Placed p idx) (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "lsWl") ((lsWlSpec w).withCost fun x _ =>
      lsWlCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (by simp [arrayMod]))
  have hqnew := queueNew_meets (w := w) (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by simp [stackMod]))
  have henq := enqueue_meets (w := w) (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by simp [stackMod]))
  have hdeq := dequeue_meets (w := w) (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by simp [stackMod]))
  have hqsz := queueSize_meets (w := w) (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by simp [stackMod]))
  have hincCnt := MinorDecomp.Wram.incCount_meets hw
    (hinc.get (n := "incCount") (b := fun _ => MinorDecomp.Wram.incCount) (by simp [MinorDecomp.Wram.incMod]))
  have hincFill := MinorDecomp.Wram.incFill_meets hw
    (hinc.get (n := "incFill") (b := fun _ => MinorDecomp.Wram.incFill) (by simp [MinorDecomp.Wram.incMod]))
  have hincB := MinorDecomp.Wram.incBuild_meets hw
    (hinc.get (n := "incBuild")
      (b := fun idx => MinorDecomp.Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
      (by simp [MinorDecomp.Wram.incMod])) hincCnt hpre hincFill
  have hscan := Flow.flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (by unfold Flow.flowMod; wram_module_mem)) henq
  have hbfs := Flow.flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound") (by unfold Flow.flowMod; wram_module_mem)) hfill henq hdeq hqsz hscan
  have hrem := Flow.flowAugRemove_meets (w := w) (hfl.get (n := "flowAugRemove") (by unfold Flow.flowMod; wram_module_mem))
  have hadd := Flow.flowAugAdd_meets (w := w) (hfl.get (n := "flowAugAdd") (by unfold Flow.flowMod; wram_module_mem))
  have hwo := Flow.flowWriteOnePath_meets (w := w) (hfl.get (n := "flowWriteOnePath") (by unfold Flow.flowMod; wram_module_mem))
  have hwP := Flow.flowWritePaths_meets (w := w) (hfl.get (n := "flowWritePaths") (by unfold Flow.flowMod; wram_module_mem)) hwo
  have hwS := Flow.flowWriteSep_meets (w := w) (hfl.get (n := "flowWriteSep") (by unfold Flow.flowMod; wram_module_mem))
  have hdp := Flow.disjointPaths_meets (hfl.get (n := "disjointPaths") (by unfold Flow.flowMod; wram_module_mem))
    hfill hqnew hbfs hrem hadd hwP hwS
  have hmk := hgMarkEdge_meets (w := w) (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have hcb := hgCollectBd_meets (w := w) (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have hbd := hgComputeBd_meets (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) hmk hcb
  have hmc := hgMarkCompact_meets (w := w) (hhg.get (n := "hgMarkCompact") (by unfold hgOpsMod; wram_module_mem))
  have hcl := hgClearMarks_meets (w := w) (hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem))
  have hrow := lsEmitRow_meets (w := w) (hp.get (n := "lsEmitRow") (by unfold connChipSeedMod; wram_module_mem))
  have hclq := lsEmitClique_meets (hp.get (n := "lsEmitClique") (by unfold connChipSeedMod; wram_module_mem)) hrow
  have hpri := lsPrimal_meets (hp.get (n := "lsPrimal") (by unfold connChipSeedMod; wram_module_mem)) hbd hmc hclq hincB
  have hbdi := lsBdIdx_meets (w := w) (hp.get (n := "lsBdIdx") (by unfold connChipSeedMod; wram_module_mem))
  have hprep := lsPrep_meets (hp.get (n := "lsPrep") (by unfold connChipSeedMod; wram_module_mem)) hpri hbdi
  have hodo := lsOdoNext_meets (w := w) (hp.get (n := "lsOdoNext") (by unfold connChipSeedMod; wram_module_mem))
  have hsm := lsSetMarks_meets (hp.get (n := "lsSetMarks") (by unfold connChipSeedMod; wram_module_mem)) hfill
  have htry := lsTrySplit_meets (hp.get (n := "lsTrySplit") (by unfold connChipSeedMod; wram_module_mem)) hsm hdp hfill
  have hsrh := lsSearch_meets (hp.get (n := "lsSearch") (by unfold connChipSeedMod; wram_module_mem)) htry hodo hfill
  have hms := lsMarkSide_meets (w := w) (hp.get (n := "lsMarkSide") (by unfold connChipSeedMod; wram_module_mem))
  have hei := lsEdgeInside_meets (w := w) (hp.get (n := "lsEdgeInside") (by unfold connChipSeedMod; wram_module_mem))
  have hflg := lsFlags_meets (hp.get (n := "lsFlags") (by unfold connChipSeedMod; wram_module_mem)) hei
  have hcor := lsBipCore_meets (hp.get (n := "lsBipCore") (by unfold connChipSeedMod; wram_module_mem)) hsrh hms hflg hfill
  have hwlr := lsWlRow_meets (hp.get (n := "lsWlRow") (by unfold connChipSeedMod; wram_module_mem)) hcor
  have hwll := lsWlLoop_meets (hp.get (n := "lsWlLoop") (by unfold connChipSeedMod; wram_module_mem)) hwlr
  exact lsWl_meets (hp.get (n := "lsWl") (by unfold connChipSeedMod; wram_module_mem)) hprep hwll hcl

private lemma seed_kwMain_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hhg : hgOpsMod.Placed p idx)
    (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "kwMain") ((kwMainSpec w).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p) := by
  have ⟨hchip, hviol⟩ := seed_lcChip_meets (w := w) harr hhg hp
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by simp [arrayMod]))
  have hmk := hgMarkEdge_meets (w := w) (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have hcb := hgCollectBd_meets (w := w) (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have hbd := hgComputeBd_meets (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) hmk hcb
  have hpow := lcPow_meets (w := w) (hp.get (n := "lcPow") (by unfold connChipSeedMod; wram_module_mem))
  have hml := lcMarkList_meets (w := w) (hp.get (n := "lcMarkList") (by unfold connChipSeedMod; wram_module_mem))
  have hodo := lsOdoNext_meets (w := w) (hp.get (n := "lsOdoNext") (by unfold connChipSeedMod; wram_module_mem))
  have hsel := kwSel_meets (w := w) (hp.get (n := "kwSel") (by unfold connChipSeedMod; wram_module_mem))
  have hwlk := kwWalk_meets (w := w) (hp.get (n := "kwWalk") (by unfold connChipSeedMod; wram_module_mem))
  have hstp := kwStep_meets (hp.get (n := "kwStep") (by unfold connChipSeedMod; wram_module_mem)) hwlk hml
  have hcol := kwCollect_meets (hp.get (n := "kwCollect") (by unfold connChipSeedMod; wram_module_mem)) hstp hml
  have hdsj := kwDisj_meets (w := w) (hp.get (n := "kwDisj") (by unfold connChipSeedMod; wram_module_mem))
  have hchk := kwCheck_meets (hp.get (n := "kwCheck") (by unfold connChipSeedMod; wram_module_mem)) hdsj hbd
  have hone := kwOne_meets (hp.get (n := "kwOne") (by unfold connChipSeedMod; wram_module_mem)) hcopy hchk
  have hscn := kwScan_meets (hp.get (n := "kwScan") (by unfold connChipSeedMod; wram_module_mem)) hone
  have hrun := kwRun_meets (hp.get (n := "kwRun") (by unfold connChipSeedMod; wram_module_mem)) hchip hscn
  have hgss := kwGuess_meets (hp.get (n := "kwGuess") (by unfold connChipSeedMod; wram_module_mem)) hsel hcol hviol hrun
  have hlp := kwLoop_meets (hp.get (n := "kwLoop") (by unfold connChipSeedMod; wram_module_mem)) hfill hgss hodo
  exact kwMain_meets (hp.get (n := "kwMain") (by unfold connChipSeedMod; wram_module_mem)) hbd hml hpow hlp

/-- **Claim 2 of Korhonen, Lemma 11.4** (and **Lemma 11.2**), fully linked in every program placing
`connChipSeedMod` together with `arrayMod`, `stackMod`, `Wram.incMod`, `Wram.compMod`,
`Flow.flowMod`, and `hgOpsMod`. -/
theorem connChipSeedMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : MinorDecomp.Wram.incMod.Placed p idx) (hcomp : MinorDecomp.Wram.compMod.Placed p idx)
    (hfl : Flow.flowMod.Placed p idx) (hhg : hgOpsMod.Placed p idx)
    (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "connChipSeed") ((connChipSeedSpec w).withCost fun x _ => connChipSeedCost x) := by
  have ⟨hchip, _⟩ := seed_lcChip_meets (w := w) harr hhg hp
  have hwl := seed_lsWl_meets hw harr hstk hinc hfl hhg hp
  have hkw := seed_kwMain_meets (w := w) harr hhg hp
  have hcs := copySlice_meets (w := w) (arrayMod_get harr (n := "copySlice") (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (by simp [arrayMod]))
  have hincCnt := MinorDecomp.Wram.incCount_meets hw
    (hinc.get (n := "incCount") (b := fun _ => MinorDecomp.Wram.incCount) (by simp [MinorDecomp.Wram.incMod]))
  have hincFill := MinorDecomp.Wram.incFill_meets hw
    (hinc.get (n := "incFill") (b := fun _ => MinorDecomp.Wram.incFill) (by simp [MinorDecomp.Wram.incMod]))
  have hincB := MinorDecomp.Wram.incBuild_meets hw
    (hinc.get (n := "incBuild")
      (b := fun idx => MinorDecomp.Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
      (by simp [MinorDecomp.Wram.incMod])) hincCnt hpre hincFill
  have hcompScan := MinorDecomp.Wram.compScan_meets (w := w)
    (hcomp.get (n := "compScan") (b := fun _ => MinorDecomp.Wram.compScan) (by simp [MinorDecomp.Wram.compMod]))
  have hcompB := MinorDecomp.Wram.components_meets hw
    (hcomp.get (n := "components") (by unfold MinorDecomp.Wram.compMod; wram_module_mem)) hcompScan
  have hmk := hgMarkEdge_meets (w := w) (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have hcb := hgCollectBd_meets (w := w) (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have hbd := hgComputeBd_meets (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) hmk hcb
  have hcl := hgClearMarks_meets (w := w) (hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem))
  have hmi := hgMarkInternalVerts_meets (w := w) (hhg.get (n := "hgMarkInternalVerts") (by unfold hgOpsMod; wram_module_mem))
  have hem := hgEmitBipEdge_meets (w := w) (hhg.get (n := "hgEmitBipEdge") (by unfold hgOpsMod; wram_module_mem))
  have hic := hgInternalComps_meets hw (hhg.get (n := "hgInternalComps") (by unfold hgOpsMod; wram_module_mem))
    hbd hmi hem hcl hincB hcompB
  have hsz := connChipSizes_meets (w := w) (hp.get (n := "connChipSizes") (by unfold connChipSeedMod; wram_module_mem))
  have hlb := connChipLabels_meets (w := w) (hp.get (n := "connChipLabels") (by unfold connChipSeedMod; wram_module_mem))
  have hcon := connChipConnected_meets hw (hp.get (n := "connChipConnected") (by unfold connChipSeedMod; wram_module_mem)) hic hlb
  have hgeo := connChipGeometry_meets (hp.get (n := "connChipGeometry") (by unfold connChipSeedMod; wram_module_mem)) hbd hsz hcon
  have hssz := connChipSmallSizes_meets (w := w) (hp.get (n := "connChipSmallSizes") (by unfold connChipSeedMod; wram_module_mem))
  have hsst := connChipSmallStore_meets (hp.get (n := "connChipSmallStore") (by unfold connChipSeedMod; wram_module_mem)) hssz
  have hone := connChipOne_meets (hp.get (n := "connChipOne") (by unfold connChipSeedMod; wram_module_mem)) hsst hgeo
  have hlnk := connChipLinked_meets (hp.get (n := "connChipLinked") (by unfold connChipSeedMod; wram_module_mem)) hkw hwl
  have htst := lemma_11_2 (hp.get (n := "connChipTest") (by unfold connChipSeedMod; wram_module_mem)) hgeo hlnk
  have hall := connChipTestAll_meets (hp.get (n := "connChipTestAll") (by unfold connChipSeedMod; wram_module_mem)) hone htst
  have hrc := connChipRunCandidate_meets (hp.get (n := "connChipRunCandidate") (by unfold connChipSeedMod; wram_module_mem)) hcs hall
  have hpr := connChipViolatorPair_meets (hp.get (n := "connChipViolatorPair") (by unfold connChipSeedMod; wram_module_mem)) hcs
  have hsc := connChipScan_meets (hp.get (n := "connChipScan") (by unfold connChipSeedMod; wram_module_mem)) hrc hpr
  have hssc := connChipSeedScan_meets (hp.get (n := "connChipSeedScan") (by unfold connChipSeedMod; wram_module_mem)) hsc
  exact connChipSeed_meets (hp.get (n := "connChipSeed") (by unfold connChipSeedMod; wram_module_mem)) hchip hssc hpr

end MinorDecomp
