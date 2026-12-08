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
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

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

local macro "lmod" h:ident m:ident n:str : term =>
  `(($h).get (n := $n) (by unfold $m; wram_module_mem))

/-- Linked `lcChip`, `lcViol`, and `kwMain` on any closed set `R` (reused by `ML44Mod`). -/
lemma seed_kwMain_meetsOn {w : ℕ} {p : Program} {idx : String → ℕ} (R : Set ℕ)
    (harr : arrayMod.Placed p idx) (hhg : hgOpsMod.Placed p idx)
    (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "kwMain") ((kwMainSpecOn w R).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p) ∧
    Meets w p (idx "lcViol") ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2) ∧
    Meets w p (idx "lcChip") ((lcChipSpecOn w R).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hmk := hgMarkEdge_meets (w := w) (lmod hhg hgOpsMod "hgMarkEdge")
  have hcb := hgCollectBd_meets (w := w) (lmod hhg hgOpsMod "hgCollectBd")
  have hbd := hgComputeBd_meets (lmod hhg hgOpsMod "hgComputeBd") hmk hcb
  have hmc := hgMarkCompact_meets (w := w) (lmod hhg hgOpsMod "hgMarkCompact")
  have hcl := hgClearMarks_meets (w := w) (lmod hhg hgOpsMod "hgClearMarks")
  have hpow := lcPow_meets (w := w) (lmod hp connChipSeedMod "lcPow")
  have hfind := lcFindNotIn_meets (w := w) (lmod hp connChipSeedMod "lcFindNotIn")
  have hemit := lcEmit_meets (w := w) (lmod hp connChipSeedMod "lcEmit")
  have hpick := lcPick_meets (lmod hp connChipSeedMod "lcPick") hfind hemit
  have hml := lcMarkList_meets (w := w) (lmod hp connChipSeedMod "lcMarkList")
  have hdeg := lcDeg_meets (w := w) (lmod hp connChipSeedMod "lcDeg")
  have hpref := lcIncPrefix_meets (w := w) (lmod hp connChipSeedMod "lcIncPrefix")
  have happ := lcAppendInc_meets (lmod hp connChipSeedMod "lcAppendInc") hml
  have hnxt := lcNext_meets (w := w) (lmod hp connChipSeedMod "lcNext")
  have hcnt := lcCount_meets (lmod hp connChipSeedMod "lcCount") hnxt
  have harg := lcArgMax_meets (w := w) (lmod hp connChipSeedMod "lcArgMax")
  have hflt := lcFilter_meets (lmod hp connChipSeedMod "lcFilter") hnxt
  have hrnd := lcRounds_meets (lmod hp connChipSeedMod "lcRounds") hcnt harg hflt
  have hviol := lcViol_meets (lmod hp connChipSeedMod "lcViol") hbd hmc hcl hcopy hrnd
  have hleaf := lcLeaf_meetsOn R (lmod hp connChipSeedMod "lcLeaf") hbd hviol hpick
  have hsec := lcSecond_meetsOn R (lmod hp connChipSeedMod "lcSecond") hdeg hpref hviol happ
  have hrec := lcRec_meetsOn R (lmod hp connChipSeedMod "lcRec") (lmod hp connChipSeedMod "lcTail") hleaf hsec
  have hchip := lcChip_meetsOn R (lmod hp connChipSeedMod "lcChip") hpow hrec
  have hodo := lsOdoNext_meets (w := w) (lmod hp connChipSeedMod "lsOdoNext")
  have hsel := kwSel_meets (w := w) (lmod hp connChipSeedMod "kwSel")
  have hwlk := kwWalk_meets (w := w) (lmod hp connChipSeedMod "kwWalk")
  have hstp := kwStep_meets (lmod hp connChipSeedMod "kwStep") hwlk hml
  have hcol := kwCollect_meets (lmod hp connChipSeedMod "kwCollect") hstp hml
  have hdsj := kwDisj_meets (w := w) (lmod hp connChipSeedMod "kwDisj")
  have hchk := kwCheck_meets (lmod hp connChipSeedMod "kwCheck") hdsj hbd
  have hone := kwOne_meets (lmod hp connChipSeedMod "kwOne") hcopy hchk
  have hscn := kwScan_meets (lmod hp connChipSeedMod "kwScan") hone
  have hrun := kwRun_meetsOn R (lmod hp connChipSeedMod "kwRun") hchip hscn
  have hgss := kwGuess_meetsOn R (lmod hp connChipSeedMod "kwGuess") hsel hcol hviol hrun
  have hlp := kwLoop_meetsOn R (lmod hp connChipSeedMod "kwLoop") hfill hgss hodo
  exact ⟨kwMain_meetsOn R (lmod hp connChipSeedMod "kwMain") hbd hml hpow hlp, hviol, hchip⟩

/-- Linked `lsWl` (reused by `ML44Mod` and `Thm12Link`). -/
lemma seed_lsWl_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : MinorDecomp.Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hhg : hgOpsMod.Placed p idx) (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "lsWl") ((lsWlSpec w).withCost fun x _ =>
      lsWlCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (by first | mem_step | simp [arrayMod]))
  have hqnew := queueNew_meets (w := w) (lmod hstk stackMod "queueNew")
  have henq := enqueue_meets (w := w) (lmod hstk stackMod "enqueue")
  have hdeq := dequeue_meets (w := w) (lmod hstk stackMod "dequeue")
  have hqsz := queueSize_meets (w := w) (lmod hstk stackMod "queueSize")
  have hincCnt := MinorDecomp.Wram.incCount_meets hw (lmod hinc MinorDecomp.Wram.incMod "incCount")
  have hincFill := MinorDecomp.Wram.incFill_meets hw (lmod hinc MinorDecomp.Wram.incMod "incFill")
  have hincB := MinorDecomp.Wram.incBuild_meets hw (lmod hinc MinorDecomp.Wram.incMod "incBuild") hincCnt hpre hincFill
  have hscan := Flow.flowBfsScanOut_meets (w := w) (lmod hfl Flow.flowMod "flowBfsScanOut") henq
  have hbfs := Flow.flowBfsRound_meets (w := w) (lmod hfl Flow.flowMod "flowBfsRound") hfill henq hdeq hqsz hscan
  have hrem := Flow.flowAugRemove_meets (w := w) (lmod hfl Flow.flowMod "flowAugRemove")
  have hadd := Flow.flowAugAdd_meets (w := w) (lmod hfl Flow.flowMod "flowAugAdd")
  have hwo := Flow.flowWriteOnePath_meets (w := w) (lmod hfl Flow.flowMod "flowWriteOnePath")
  have hwP := Flow.flowWritePaths_meets (w := w) (lmod hfl Flow.flowMod "flowWritePaths") hwo
  have hwS := Flow.flowWriteSep_meets (w := w) (lmod hfl Flow.flowMod "flowWriteSep")
  have hdp := Flow.disjointPaths_meets (lmod hfl Flow.flowMod "disjointPaths") hfill hqnew hbfs hrem hadd hwP hwS
  have hmk := hgMarkEdge_meets (w := w) (lmod hhg hgOpsMod "hgMarkEdge")
  have hcb := hgCollectBd_meets (w := w) (lmod hhg hgOpsMod "hgCollectBd")
  have hbd := hgComputeBd_meets (lmod hhg hgOpsMod "hgComputeBd") hmk hcb
  have hmc := hgMarkCompact_meets (w := w) (lmod hhg hgOpsMod "hgMarkCompact")
  have hcl := hgClearMarks_meets (w := w) (lmod hhg hgOpsMod "hgClearMarks")
  have hrow := lsEmitRow_meets (w := w) (lmod hp connChipSeedMod "lsEmitRow")
  have hclq := lsEmitClique_meets (lmod hp connChipSeedMod "lsEmitClique") hrow
  have hpri := lsPrimal_meets (lmod hp connChipSeedMod "lsPrimal") hbd hmc hclq hincB
  have hbdi := lsBdIdx_meets (w := w) (lmod hp connChipSeedMod "lsBdIdx")
  have hprep := lsPrep_meets (lmod hp connChipSeedMod "lsPrep") hpri hbdi
  have hodo := lsOdoNext_meets (w := w) (lmod hp connChipSeedMod "lsOdoNext")
  have hsm := lsSetMarks_meets (lmod hp connChipSeedMod "lsSetMarks") hfill
  have htry := lsTrySplit_meets (lmod hp connChipSeedMod "lsTrySplit") hsm hdp hfill
  have hsrh := lsSearch_meets (lmod hp connChipSeedMod "lsSearch") htry hodo hfill
  have hms := lsMarkSide_meets (w := w) (lmod hp connChipSeedMod "lsMarkSide")
  have hei := lsEdgeInside_meets (w := w) (lmod hp connChipSeedMod "lsEdgeInside")
  have hflg := lsFlags_meets (lmod hp connChipSeedMod "lsFlags") hei
  have hcor := lsBipCore_meets (lmod hp connChipSeedMod "lsBipCore") hsrh hms hflg hfill
  have hwlr := lsWlRow_meets (lmod hp connChipSeedMod "lsWlRow") hcor
  have hwll := lsWlLoop_meets (lmod hp connChipSeedMod "lsWlLoop") hwlr
  exact lsWl_meets (lmod hp connChipSeedMod "lsWl") hprep hwll hcl

/-- **Claim 2 of Korhonen, Lemma 11.4** (and **Lemma 11.2**), fully linked in every program placing
`connChipSeedMod` together with `arrayMod`, `stackMod`, `Wram.incMod`, `Wram.compMod`,
`Flow.flowMod`, and `hgOpsMod`. -/
theorem connChipSeedMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : MinorDecomp.Wram.incMod.Placed p idx) (hcomp : MinorDecomp.Wram.compMod.Placed p idx)
    (hfl : Flow.flowMod.Placed p idx) (hhg : hgOpsMod.Placed p idx)
    (hp : connChipSeedMod.Placed p idx) :
    Meets w p (idx "connChipSeed") ((connChipSeedSpec w).withCost fun x _ => connChipSeedCost x) := by
  have ⟨hkw, _, hchip⟩ := seed_kwMain_meetsOn (w := w) Set.univ harr hhg hp
  rw [kwMainSpecOn_univ] at hkw; rw [lcChipSpecOn_univ] at hchip
  have hwl := seed_lsWl_meets hw harr hstk hinc hfl hhg hp
  have hcs := copySlice_meets (w := w) (arrayMod_get harr (n := "copySlice") (by first | mem_step | simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (by first | mem_step | simp [arrayMod]))
  have hincCnt := MinorDecomp.Wram.incCount_meets hw (lmod hinc MinorDecomp.Wram.incMod "incCount")
  have hincFill := MinorDecomp.Wram.incFill_meets hw (lmod hinc MinorDecomp.Wram.incMod "incFill")
  have hincB := MinorDecomp.Wram.incBuild_meets hw (lmod hinc MinorDecomp.Wram.incMod "incBuild") hincCnt hpre hincFill
  have hcompScan := MinorDecomp.Wram.compScan_meets (w := w) (lmod hcomp MinorDecomp.Wram.compMod "compScan")
  have hcompB := MinorDecomp.Wram.components_meets hw (lmod hcomp MinorDecomp.Wram.compMod "components") hcompScan
  have hmk := hgMarkEdge_meets (w := w) (lmod hhg hgOpsMod "hgMarkEdge")
  have hcb := hgCollectBd_meets (w := w) (lmod hhg hgOpsMod "hgCollectBd")
  have hbd := hgComputeBd_meets (lmod hhg hgOpsMod "hgComputeBd") hmk hcb
  have hcl := hgClearMarks_meets (w := w) (lmod hhg hgOpsMod "hgClearMarks")
  have hmi := hgMarkInternalVerts_meets (w := w) (lmod hhg hgOpsMod "hgMarkInternalVerts")
  have hem := hgEmitBipEdge_meets (w := w) (lmod hhg hgOpsMod "hgEmitBipEdge")
  have hic := hgInternalComps_meets hw (lmod hhg hgOpsMod "hgInternalComps") hbd hmi hem hcl hincB hcompB
  have hsz := connChipSizes_meets (w := w) (lmod hp connChipSeedMod "connChipSizes")
  have hlb := connChipLabels_meets (w := w) (lmod hp connChipSeedMod "connChipLabels")
  have hcon := connChipConnected_meets hw (lmod hp connChipSeedMod "connChipConnected") hic hlb
  have hgeo := connChipGeometry_meets (lmod hp connChipSeedMod "connChipGeometry") hbd hsz hcon
  have hssz := connChipSmallSizes_meets (w := w) (lmod hp connChipSeedMod "connChipSmallSizes")
  have hsst := connChipSmallStore_meets (lmod hp connChipSeedMod "connChipSmallStore") hssz
  have hone := connChipOne_meets (lmod hp connChipSeedMod "connChipOne") hsst hgeo
  have hlnk := connChipLinked_meets (lmod hp connChipSeedMod "connChipLinked") hkw hwl
  have htst := lemma_11_2 (lmod hp connChipSeedMod "connChipTest") hgeo hlnk
  have hall := connChipTestAll_meets (lmod hp connChipSeedMod "connChipTestAll") hone htst
  have hrc := connChipRunCandidate_meets (lmod hp connChipSeedMod "connChipRunCandidate") hcs hall
  have hpr := connChipViolatorPair_meets (lmod hp connChipSeedMod "connChipViolatorPair") hcs
  have hsc := connChipScan_meets (lmod hp connChipSeedMod "connChipScan") hrc hpr
  have hssc := connChipSeedScan_meets (lmod hp connChipSeedMod "connChipSeedScan") hsc
  exact connChipSeed_meets (lmod hp connChipSeedMod "connChipSeed") hchip hssc hpr

end MinorDecomp
