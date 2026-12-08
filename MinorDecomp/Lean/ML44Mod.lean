module

public import MinorDecomp.Lean.UpWLBound
public import MinorDecomp.Lean.TangleUnbrAlgoSeedMod
public import MinorDecomp.Lean.TangleUnbrAlgoDecompMod
public import MinorDecomp.Lean.SBDSplitPartition
public import MinorDecomp.Lean.SBDSplitFamily
public import MinorDecomp.Lean.SBDContract
public import MinorDecomp.Lean.DownWLPart
public import MinorDecomp.Lean.DownWLRoot
public import MinorDecomp.Lean.SmallAdhesionBfs
public import MinorDecomp.Wram.Module
public import MinorDecomp.Flow.AugWriteProof
public import MinorDecomp.Flow.BfsProof
public import MinorDecomp.Flow.MainProof
public import MinorDecomp.Lean.SBDContractInto
public import MinorDecomp.Lean.SBDContractHelpers
public import MinorDecomp.Lean.DownWLPartSplit
public import MinorDecomp.Lean.DownWLPartTest
public import MinorDecomp.Lean.LocalSearchBdIdx
public import MinorDecomp.Lean.LocalSearchCore
public import MinorDecomp.Lean.LocalSearchEmit
public import MinorDecomp.Lean.LocalSearchFlags
public import MinorDecomp.Lean.LocalSearchMarks
public import MinorDecomp.Lean.LocalSearchOdo
public import MinorDecomp.Lean.LocalSearchPrep
public import MinorDecomp.Lean.LocalSearchPrimal
public import MinorDecomp.Lean.LocalSearchSide
public import MinorDecomp.Lean.LocalSearchTry
public import MinorDecomp.Lean.LocalSearchWl
public import MinorDecomp.Lean.LocalSearchWlLoop
public import MinorDecomp.Lean.LocalSearchWlRow
public import MinorDecomp.Lean.HGraphOps
public import MinorDecomp.Lean.SBDSplit
public import MinorDecomp.Lean.SBDSplitHelpers
public import MinorDecomp.Lean.SBDSplitMoveLoop
public import MinorDecomp.Lean.SBDSplitSetup
public import MinorDecomp.Lean.SBDSplitSetupArena
import all MinorDecomp.Lean.UpWLTurn
import all MinorDecomp.Lean.UpWLCase1
import all MinorDecomp.Lean.UpWLFilter
import all MinorDecomp.Lean.UpWLStep
import all MinorDecomp.Lean.UpWLLoop
import all MinorDecomp.Lean.UpWLShift
import all MinorDecomp.Lean.UpWLRefOne
import all MinorDecomp.Lean.UpWLRefine
import all MinorDecomp.Lean.UpWLLemma101
import all MinorDecomp.Lean.SBDSplitPartition
import all MinorDecomp.Lean.UpWLCase2Fin
import all MinorDecomp.Lean.UpWLCase2
import all MinorDecomp.Lean.UpWLRun
import all MinorDecomp.Lean.UpWLMain
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The procedures of Main Lemma 4.4, linked

The program `upMain` of Main Lemma 4.4 (`UpWLMain.lean`) calls the loop of Main Lemma 4.4, which
calls Lemma 10.1 (`kpLemma101`), Lemma 7.4 (`kwMain`, the violator test `lcViol`), the split of
Lemma 4.3 (`pwPart`), the contraction and the splits of the store (`sbdContractInto`, `sbdSplit`,
`sbdSplitFamily`, `sbdSplitPartitionImplicit`), and the search from the root (`saBfs`).

This file puts the procedures of the loop into one module (`upMod`), with the procedures of Main
Lemma 4.3 that it calls (as in `dwMod` of `Thm12Mod.lean`), and proves that `upMain` meets
`upMainSpec` in every program that places `upMod` and the modules it uses (`upMain_linked`). The proof follows the calls from the leaves up, as `dwLemma43_linked` does for
Main Lemma 4.3. Only `upMain_linked` is used later.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-- The procedures of the loop of Main Lemma 4.4 and of Lemma 10.1. -/
def upMod : Module String :=
  ⟨[("upParHalf", fun _ => upParHalf),
    ("upTest", fun _ => upTest),
    ("upCase1", fun idx => upCase1 (idx "sbdContractInto")),
    ("kpFilter", fun _ => kpFilter),
    ("kpStep", fun idx => kpStep (idx "kwMain") (idx "kpFilter") (idx "lcViol")),
    ("kpLoop", fun idx => kpLoop (idx "kpStep")),
    ("kpShift", fun _ => kpShift),
    ("kpRefOne", fun idx => kpRefOne (idx "pwPart") (idx "kpShift")),
    ("kpRefine", fun idx => kpRefine (idx "kpRefOne")),
    ("kpLemma101", fun idx => kpLemma101 (idx "kpLoop") (idx "kpRefine")),
    ("sbdSplitPartitionImplicit", fun idx =>
      sbdSplitPartitionImplicit (idx "sbdSplit") (idx "sbdSplitFamily")),
    ("upC2Fin", fun idx => upC2Fin (idx "sbdSplit") (idx "sbdSplitPartitionImplicit")),
    ("upCase2", fun idx => upCase2 (idx "kpLemma101") (idx "upC2Fin")),
    ("upStep", fun idx => upStep (idx "upParHalf") (idx "upCase1") (idx "upCase2")),
    ("upLoop", fun idx => upLoop (idx "upTest") (idx "upStep")),
    ("upMain", fun idx => upMain (idx "dwRoot") (idx "saBfs") (idx "upLoop")),
    ("sbdMarkEdgeGlob", fun _ => sbdMarkEdgeGlob),
    ("sbdContractMoveLoop", fun idx => sbdContractMoveLoop (idx "sbdCopyEdgeGlob")
      (idx "sbdUnlinkHalf") (idx "sbdLinkHalf") (idx "hgAddEdge") (idx "hgDelEdge")),
    ("sbdContractFinalize", fun _ => sbdContractFinalize),
    ("sbdContractInto", fun idx => sbdContractInto (idx "sbdMarkEdgeGlob")
      (idx "sbdClearGlobMarks") (idx "sbdContractMoveLoop") (idx "sbdUnlinkHalf")
      (idx "hgDelEdge") (idx "sbdContractFinalize")),
    ("saBfs", fun _ => saBfs),
    ("sbdSplitFamily", fun idx => sbdSplitFamily (idx "sbdSplit")),
    ("dwRoot", fun _ => dwRoot),
    ("pwSplit", fun idx => pwSplit (idx "copy")),
    ("pwTest", fun idx => DownWL.pwTest (idx "lsWl") (idx "pwSplit")),
    ("pwPart", fun idx => DownWL.pwPart (idx "pwTest"))]⟩

theorem upMod_noRand : upMod.NoRand := by
  intro q hq idx
  simp only [upMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | wram_no_rand
    | apply saBfs_noRand
    | apply pwSplit_noRand
    | apply DownWL.pwTest_noRand
    | apply DownWL.pwPart_noRand

/-- Lemma 7.4 on the hyperedges of a set `R`, linked (`kwMain_meetsOn`). The proof is
`seed_kwMain_meets` of `TangleUnbrAlgoSeedMod.lean` with the versions on `R` of the steps. -/
theorem kwMain_linkedOn {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hhg : hgOpsMod.Placed p idx)
    (hp : connChipSeedMod.Placed p idx) (R : Set ℕ) :
    Meets w p (idx "kwMain") ((kwMainSpecOn w R).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p) ∧
    Meets w p (idx "lcViol") ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hmk := hgMarkEdge_meets (w := w)
    (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have hcb := hgCollectBd_meets (w := w)
    (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have hbd := hgComputeBd_meets
    (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) hmk hcb
  have hmc := hgMarkCompact_meets (w := w)
    (hhg.get (n := "hgMarkCompact") (by unfold hgOpsMod; wram_module_mem))
  have hcl := hgClearMarks_meets (w := w)
    (hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem))
  have hpow := lcPow_meets (w := w)
    (hp.get (n := "lcPow") (by unfold connChipSeedMod; wram_module_mem))
  have hfind := lcFindNotIn_meets (w := w)
    (hp.get (n := "lcFindNotIn") (by unfold connChipSeedMod; wram_module_mem))
  have hemit := lcEmit_meets (w := w)
    (hp.get (n := "lcEmit") (by unfold connChipSeedMod; wram_module_mem))
  have hpick := lcPick_meets
    (hp.get (n := "lcPick") (by unfold connChipSeedMod; wram_module_mem)) hfind hemit
  have hml := lcMarkList_meets (w := w)
    (hp.get (n := "lcMarkList") (by unfold connChipSeedMod; wram_module_mem))
  have hdeg := lcDeg_meets (w := w)
    (hp.get (n := "lcDeg") (by unfold connChipSeedMod; wram_module_mem))
  have hpref := lcIncPrefix_meets (w := w)
    (hp.get (n := "lcIncPrefix") (by unfold connChipSeedMod; wram_module_mem))
  have happ := lcAppendInc_meets
    (hp.get (n := "lcAppendInc") (by unfold connChipSeedMod; wram_module_mem)) hml
  have hnxt := lcNext_meets (w := w)
    (hp.get (n := "lcNext") (by unfold connChipSeedMod; wram_module_mem))
  have hcnt := lcCount_meets
    (hp.get (n := "lcCount") (by unfold connChipSeedMod; wram_module_mem)) hnxt
  have harg := lcArgMax_meets (w := w)
    (hp.get (n := "lcArgMax") (by unfold connChipSeedMod; wram_module_mem))
  have hflt := lcFilter_meets
    (hp.get (n := "lcFilter") (by unfold connChipSeedMod; wram_module_mem)) hnxt
  have hrnd := lcRounds_meets
    (hp.get (n := "lcRounds") (by unfold connChipSeedMod; wram_module_mem)) hcnt harg hflt
  have hviol := lcViol_meets
    (hp.get (n := "lcViol") (by unfold connChipSeedMod; wram_module_mem)) hbd hmc hcl hcopy hrnd
  have hleaf := lcLeaf_meetsOn R
    (hp.get (n := "lcLeaf") (by unfold connChipSeedMod; wram_module_mem)) hbd hviol hpick
  have hsec := lcSecond_meetsOn R
    (hp.get (n := "lcSecond") (by unfold connChipSeedMod; wram_module_mem)) hdeg hpref hviol happ
  have hrec := lcRec_meetsOn R
    (hp.get (n := "lcRec") (by unfold connChipSeedMod; wram_module_mem))
    (hp.get (n := "lcTail") (by unfold connChipSeedMod; wram_module_mem)) hleaf hsec
  have hchip := lcChip_meetsOn R
    (hp.get (n := "lcChip") (by unfold connChipSeedMod; wram_module_mem)) hpow hrec
  have hodo := lsOdoNext_meets (w := w)
    (hp.get (n := "lsOdoNext") (by unfold connChipSeedMod; wram_module_mem))
  have hsel := kwSel_meets (w := w)
    (hp.get (n := "kwSel") (by unfold connChipSeedMod; wram_module_mem))
  have hwlk := kwWalk_meets (w := w)
    (hp.get (n := "kwWalk") (by unfold connChipSeedMod; wram_module_mem))
  have hstp := kwStep_meets
    (hp.get (n := "kwStep") (by unfold connChipSeedMod; wram_module_mem)) hwlk hml
  have hcol := kwCollect_meets
    (hp.get (n := "kwCollect") (by unfold connChipSeedMod; wram_module_mem)) hstp hml
  have hdsj := kwDisj_meets (w := w)
    (hp.get (n := "kwDisj") (by unfold connChipSeedMod; wram_module_mem))
  have hchk := kwCheck_meets
    (hp.get (n := "kwCheck") (by unfold connChipSeedMod; wram_module_mem)) hdsj hbd
  have hone := kwOne_meets
    (hp.get (n := "kwOne") (by unfold connChipSeedMod; wram_module_mem)) hcopy hchk
  have hscn := kwScan_meets
    (hp.get (n := "kwScan") (by unfold connChipSeedMod; wram_module_mem)) hone
  have hrun := kwRun_meetsOn R
    (hp.get (n := "kwRun") (by unfold connChipSeedMod; wram_module_mem)) hchip hscn
  have hgss := kwGuess_meetsOn R
    (hp.get (n := "kwGuess") (by unfold connChipSeedMod; wram_module_mem)) hsel hcol hviol hrun
  have hlp := kwLoop_meetsOn R
    (hp.get (n := "kwLoop") (by unfold connChipSeedMod; wram_module_mem)) hfill hgss hodo
  exact ⟨kwMain_meetsOn R
    (hp.get (n := "kwMain") (by unfold connChipSeedMod; wram_module_mem)) hbd hml hpow hlp, hviol⟩

/-- **Main Lemma 4.4, linked**: `upMain` meets `upMainSpec` in every program that places `upMod`
and the modules it uses. -/
theorem upMain_linked {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hg : Wram.wramGraphMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hhg : hgOpsMod.Placed p idx) (hseed : connChipSeedMod.Placed p idx)
    (hdec : connChipDecompMod.Placed p idx) (hup : upMod.Placed p idx) :
    Meets w p (idx "upMain") ((upMainSpec w).withCost fun x _ => upMainCost x.k x.G x.wd) := by
  have hinc := Wram.wramGraphMod_placed_inc hg
  have h_dwRoot := dwRoot_meets_up (w := w)
      (hup.get (n := "dwRoot") (by unfold upMod; wram_module_mem))
  have h_saBfs := SBDState.saBfs_meets (w := w)
      (hup.get (n := "saBfs") (by unfold upMod; wram_module_mem))
  have h_sbdMarkEdgeGlob := sbdMarkEdgeGlob_meets (w := w)
      (hup.get (n := "sbdMarkEdgeGlob") (by unfold upMod; wram_module_mem))
  have h_sbdClearGlobMarks := sbdClearGlobMarks_meets (w := w)
      (hdec.get (n := "sbdClearGlobMarks") (by unfold connChipDecompMod; wram_module_mem))
  have h_hgAddInc := hgAddInc_meets (w := w)
      (hhg.get (n := "hgAddInc") (by unfold hgOpsMod; wram_module_mem))
  have h_sbdCopyEdgeGlob := sbdCopyEdgeGlob_meets (w := w)
      (hdec.get (n := "sbdCopyEdgeGlob") (by unfold connChipDecompMod; wram_module_mem)) h_hgAddInc
  have h_sbdUnlinkHalf := sbdUnlinkHalf_meets (w := w)
      (hdec.get (n := "sbdUnlinkHalf") (by unfold connChipDecompMod; wram_module_mem))
  have h_sbdLinkHalf := sbdLinkHalf_meets (w := w)
      (hdec.get (n := "sbdLinkHalf") (by unfold connChipDecompMod; wram_module_mem))
  have h_hgAddEdge := hgAddEdge_meets (w := w)
      (hhg.get (n := "hgAddEdge") (by unfold hgOpsMod; wram_module_mem))
  have h_hgUnlinkSlot := hgUnlinkSlot_meets (w := w)
      (hhg.get (n := "hgUnlinkSlot") (by unfold hgOpsMod; wram_module_mem))
  have h_hgDelEdge := hgDelEdge_meets (w := w)
      (hhg.get (n := "hgDelEdge") (by unfold hgOpsMod; wram_module_mem)) h_hgUnlinkSlot
  have h_sbdContractMoveLoop := sbdContractMoveLoop_meets (w := w)
      (hup.get (n := "sbdContractMoveLoop") (by unfold upMod; wram_module_mem)) h_sbdCopyEdgeGlob
      h_sbdUnlinkHalf h_sbdLinkHalf h_hgAddEdge h_hgDelEdge
  have h_sbdContractFinalize := sbdContractFinalize_meets (w := w)
      (hup.get (n := "sbdContractFinalize") (by unfold upMod; wram_module_mem))
  have h_sbdContractInto := sbdContractInto_meets (w := w)
      (hup.get (n := "sbdContractInto") (by unfold upMod; wram_module_mem)) h_sbdMarkEdgeGlob
      h_sbdClearGlobMarks h_sbdContractMoveLoop h_sbdUnlinkHalf h_hgDelEdge h_sbdContractFinalize
  have h_hgMarkEdge := hgMarkEdge_meets (w := w)
      (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have h_hgCollectBd := hgCollectBd_meets (w := w)
      (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have h_hgComputeBd := hgComputeBd_meets (w := w)
      (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) h_hgMarkEdge
      h_hgCollectBd
  have h_hgClearMarks := hgClearMarks_meets (w := w)
      (hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem))
  have h_prefixSums := WordRAM.Std.prefixSums_meets (w := w)
      (arrayMod_get harr (n := "prefixSums") (by first | mem_step | simp [arrayMod]))
  have h_incCount := Wram.incCount_meets (w := w) hw
      (hinc.get (n := "incCount") (by unfold Wram.incMod; wram_module_mem))
  have h_incFill := Wram.incFill_meets (w := w) hw
      (hinc.get (n := "incFill") (by unfold Wram.incMod; wram_module_mem))
  have h_incBuild := Wram.incBuild_meets (w := w) hw
      (hinc.get (n := "incBuild") (by unfold Wram.incMod; wram_module_mem)) h_incCount h_prefixSums
      h_incFill
  have h_copy := WordRAM.Std.copy_meets (w := w)
      (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have h_fill := WordRAM.Std.fill_meets (w := w)
      (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have h_sbdMapGlobList := sbdMapGlobList_meets (w := w)
      (hdec.get (n := "sbdMapGlobList") (by unfold connChipDecompMod; wram_module_mem))
  have h_sbdAddAdhList := sbdAddAdhList_meets (w := w)
      (hdec.get (n := "sbdAddAdhList") (by unfold connChipDecompMod; wram_module_mem))
  have h_hgAddIncList := hgAddIncList_meets (w := w)
      (hhg.get (n := "hgAddIncList") (by unfold hgOpsMod; wram_module_mem)) h_hgAddInc
  have h_sbdSplitSetupArena := sbdSplitSetupArena_meets (w := w)
      (hdec.get (n := "sbdSplitSetupArena") (by unfold connChipDecompMod; wram_module_mem))
      h_hgAddEdge h_hgAddIncList h_sbdCopyEdgeGlob
  have h_sbdSplitSetup := sbdSplitSetup_meets (w := w)
      (hdec.get (n := "sbdSplitSetup") (by unfold connChipDecompMod; wram_module_mem)) h_hgComputeBd
      h_sbdMapGlobList h_sbdAddAdhList h_sbdLinkHalf h_sbdSplitSetupArena
  have h_sbdCheckParMoved := sbdCheckParMoved_meets (w := w)
      (hdec.get (n := "sbdCheckParMoved") (by unfold connChipDecompMod; wram_module_mem))
  have h_sbdSplitMoveLoop := sbdSplitMoveLoop_meets (w := w)
      (hdec.get (n := "sbdSplitMoveLoop") (by unfold connChipDecompMod; wram_module_mem))
      h_sbdCheckParMoved h_hgAddEdge h_sbdCopyEdgeGlob h_sbdUnlinkHalf h_sbdLinkHalf h_hgDelEdge
  have h_sbdSplitFinalize := sbdSplitFinalize_meets (w := w)
      (hdec.get (n := "sbdSplitFinalize") (by unfold connChipDecompMod; wram_module_mem))
  have h_sbdSplit := sbdSplit_meets (w := w)
      (hdec.get (n := "sbdSplit") (by unfold connChipDecompMod; wram_module_mem)) h_sbdSplitSetup
      h_sbdSplitMoveLoop h_sbdClearGlobMarks h_sbdSplitFinalize
  have h_sbdSplitFamily := sbdSplitFamily_meets (w := w)
      (hup.get (n := "sbdSplitFamily") (by unfold upMod; wram_module_mem)) h_sbdSplit
  have h_queueNew := WordRAM.Std.queueNew_meets (w := w)
      (hstk.get (n := "queueNew") (by unfold stackMod; wram_module_mem))
  have h_enqueue := WordRAM.Std.enqueue_meets (w := w)
      (hstk.get (n := "enqueue") (by unfold stackMod; wram_module_mem))
  have h_dequeue := WordRAM.Std.dequeue_meets (w := w)
      (hstk.get (n := "dequeue") (by unfold stackMod; wram_module_mem))
  have h_queueSize := WordRAM.Std.queueSize_meets (w := w)
      (hstk.get (n := "queueSize") (by unfold stackMod; wram_module_mem))
  have h_flowBfsScanOut := Flow.flowBfsScanOut_meets (w := w)
      (hfl.get (n := "flowBfsScanOut") (by unfold Flow.flowMod; wram_module_mem)) h_enqueue
  have h_flowBfsRound := Flow.flowBfsRound_meets (w := w)
      (hfl.get (n := "flowBfsRound") (by unfold Flow.flowMod; wram_module_mem)) h_fill h_enqueue
      h_dequeue h_queueSize h_flowBfsScanOut
  have h_flowAugRemove := Flow.flowAugRemove_meets (w := w)
      (hfl.get (n := "flowAugRemove") (by unfold Flow.flowMod; wram_module_mem))
  have h_flowAugAdd := Flow.flowAugAdd_meets (w := w)
      (hfl.get (n := "flowAugAdd") (by unfold Flow.flowMod; wram_module_mem))
  have h_flowWriteOnePath := Flow.flowWriteOnePath_meets (w := w)
      (hfl.get (n := "flowWriteOnePath") (by unfold Flow.flowMod; wram_module_mem))
  have h_flowWritePaths := Flow.flowWritePaths_meets (w := w)
      (hfl.get (n := "flowWritePaths") (by unfold Flow.flowMod; wram_module_mem)) h_flowWriteOnePath
  have h_flowWriteSep := Flow.flowWriteSep_meets (w := w)
      (hfl.get (n := "flowWriteSep") (by unfold Flow.flowMod; wram_module_mem))
  have h_disjointPaths := Flow.disjointPaths_meets (w := w)
      (hfl.get (n := "disjointPaths") (by unfold Flow.flowMod; wram_module_mem)) h_fill h_queueNew
      h_flowBfsRound h_flowAugRemove h_flowAugAdd h_flowWritePaths h_flowWriteSep
  have h_hgMarkCompact := hgMarkCompact_meets (w := w)
      (hhg.get (n := "hgMarkCompact") (by unfold hgOpsMod; wram_module_mem))
  have h_lsEmitRow := lsEmitRow_meets (w := w)
      (hseed.get (n := "lsEmitRow") (by unfold connChipSeedMod; wram_module_mem))
  have h_lsEmitClique := lsEmitClique_meets (w := w)
      (hseed.get (n := "lsEmitClique") (by unfold connChipSeedMod; wram_module_mem)) h_lsEmitRow
  have h_lsPrimal := lsPrimal_meets (w := w)
      (hseed.get (n := "lsPrimal") (by unfold connChipSeedMod; wram_module_mem)) h_hgComputeBd
      h_hgMarkCompact h_lsEmitClique h_incBuild
  have h_lsBdIdx := lsBdIdx_meets (w := w)
      (hseed.get (n := "lsBdIdx") (by unfold connChipSeedMod; wram_module_mem))
  have h_lsPrep := lsPrep_meets (w := w)
      (hseed.get (n := "lsPrep") (by unfold connChipSeedMod; wram_module_mem)) h_lsPrimal h_lsBdIdx
  have h_lsSetMarks := lsSetMarks_meets (w := w)
      (hseed.get (n := "lsSetMarks") (by unfold connChipSeedMod; wram_module_mem)) h_fill
  have h_lsTrySplit := lsTrySplit_meets (w := w)
      (hseed.get (n := "lsTrySplit") (by unfold connChipSeedMod; wram_module_mem)) h_lsSetMarks
      h_disjointPaths h_fill
  have h_lsOdoNext := lsOdoNext_meets (w := w)
      (hseed.get (n := "lsOdoNext") (by unfold connChipSeedMod; wram_module_mem))
  have h_lsSearch := lsSearch_meets (w := w)
      (hseed.get (n := "lsSearch") (by unfold connChipSeedMod; wram_module_mem)) h_lsTrySplit
      h_lsOdoNext h_fill
  have h_lsMarkSide := lsMarkSide_meets (w := w)
      (hseed.get (n := "lsMarkSide") (by unfold connChipSeedMod; wram_module_mem))
  have h_lsEdgeInside := lsEdgeInside_meets (w := w)
      (hseed.get (n := "lsEdgeInside") (by unfold connChipSeedMod; wram_module_mem))
  have h_lsFlags := lsFlags_meets (w := w)
      (hseed.get (n := "lsFlags") (by unfold connChipSeedMod; wram_module_mem)) h_lsEdgeInside
  have h_lsBipCore := lsBipCore_meets (w := w)
      (hseed.get (n := "lsBipCore") (by unfold connChipSeedMod; wram_module_mem)) h_lsSearch
      h_lsMarkSide h_lsFlags h_fill
  have h_lsWlRow := lsWlRow_meets (w := w)
      (hseed.get (n := "lsWlRow") (by unfold connChipSeedMod; wram_module_mem)) h_lsBipCore
  have h_lsWlLoop := lsWlLoop_meets (w := w)
      (hseed.get (n := "lsWlLoop") (by unfold connChipSeedMod; wram_module_mem)) h_lsWlRow
  have h_lsWl := lsWl_meets (w := w)
      (hseed.get (n := "lsWl") (by unfold connChipSeedMod; wram_module_mem)) h_lsPrep h_lsWlLoop
      h_hgClearMarks
  have h_pwSplit := DownWL.pwSplit_meets (w := w)
      (hup.get (n := "pwSplit") (by unfold upMod; wram_module_mem)) h_copy
  have h_pwTest := DownWL.pwTest_meets (w := w)
      (hup.get (n := "pwTest") (by unfold upMod; wram_module_mem)) h_lsWl h_pwSplit
  have h_pwPart := DownWL.pwPart_meets (w := w)
      (hup.get (n := "pwPart") (by unfold upMod; wram_module_mem)) h_pwTest
  have h_kw := kwMain_linkedOn (w := w) harr hhg hseed
  -- the procedures of `upMod`
  have h_kpFilter := kpFilter_meets (w := w)
      (hup.get (n := "kpFilter") (by unfold upMod; wram_module_mem))
  have h_kpStep := kpStep_meets (w := w)
      (hup.get (n := "kpStep") (by unfold upMod; wram_module_mem)) (fun R => (h_kw R).1)
      h_kpFilter (h_kw Set.univ).2
  have h_kpLoop := kpLoop_meets (w := w)
      (hup.get (n := "kpLoop") (by unfold upMod; wram_module_mem)) h_kpStep
  have h_kpShift := kpShift_meets (w := w)
      (hup.get (n := "kpShift") (by unfold upMod; wram_module_mem))
  have h_kpRefOne := kpRefOne_meets (w := w)
      (hup.get (n := "kpRefOne") (by unfold upMod; wram_module_mem)) h_pwPart h_kpShift
  have h_kpRefine := kpRefine_meets (w := w)
      (hup.get (n := "kpRefine") (by unfold upMod; wram_module_mem)) h_kpRefOne
  have h_kpLemma101 := kpLemma101_meets (w := w)
      (hup.get (n := "kpLemma101") (by unfold upMod; wram_module_mem)) h_kpLoop h_kpRefine
  have h_part := sbdSplitPartitionImplicit_meets (w := w)
      (hup.get (n := "sbdSplitPartitionImplicit") (by unfold upMod; wram_module_mem)) h_sbdSplit
      h_sbdSplitFamily
  have h_upC2Fin := upC2Fin_meets (w := w)
      (hup.get (n := "upC2Fin") (by unfold upMod; wram_module_mem)) h_sbdSplit h_part
  have h_upCase2 := upCase2_meets (w := w)
      (hup.get (n := "upCase2") (by unfold upMod; wram_module_mem)) h_kpLemma101 h_upC2Fin
  have h_upCase1 := upCase1_meets (w := w)
      (hup.get (n := "upCase1") (by unfold upMod; wram_module_mem)) h_sbdContractInto
  have h_upParHalf := upParHalf_meets (w := w)
      (hup.get (n := "upParHalf") (by unfold upMod; wram_module_mem))
  have h_upTest := upTest_meets (w := w)
      (hup.get (n := "upTest") (by unfold upMod; wram_module_mem))
  have h_upStep := upStep_meets (w := w)
      (hup.get (n := "upStep") (by unfold upMod; wram_module_mem)) h_upParHalf h_upCase1 h_upCase2
  have h_upLoop := upLoop_meets (w := w)
      (hup.get (n := "upLoop") (by unfold upMod; wram_module_mem)) h_upTest h_upStep
  exact upMain_meets (w := w) (hup.get (n := "upMain") (by unfold upMod; wram_module_mem))
      h_dwRoot h_saBfs h_upLoop

end MinorDecomp
