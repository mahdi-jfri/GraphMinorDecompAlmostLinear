module

public import MinorDecomp.Lean.TangleUnbrAlgoDecompRun
public import MinorDecomp.Lean.TangleUnbrAlgoSeedMod
public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarMod
public import MinorDecomp.Lean.TangleUnbrAlgoEnqueueEdges
public import MinorDecomp.Lean.TangleUnbrAlgoFrontCurrent
import MinorDecomp.Lean.SBDSplit
import MinorDecomp.Lean.SBDSplitMoveLoop
import MinorDecomp.Lean.TangleUnbrAlgoInitLabels
import all MinorDecomp.Lean.DownWLCollect
import all MinorDecomp.Lean.TDToSBDAff
import all MinorDecomp.Lean.TDToSBDStarArr
import all MinorDecomp.Lean.TangleUnbrAlgoCurrent
import all MinorDecomp.Lean.TangleUnbrAlgoPrepareStar
import all MinorDecomp.Lean.TangleUnbrAlgoSplitStep
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linked deterministic module for Korhonen, Lemma 11.4 (`connChipDecompMod`)

Links every procedure called by `connChipDecomp` into a single deterministic `Module String`
(`connChipDecompMod`) alongside the standard shared modules `arrayMod`, `stackMod`, `Wram.incMod`,
`Wram.compMod`, `Flow.flowMod`, `hgOpsMod`, and `connChipSeedMod`, and proves:

* `connChipDecompMod_noRand`,
* `connChipDecompMod_meets`: exact correctness and step cost `connChipDecompCost`.

`lemma_11_4_modules` lists the modules of the concrete linked program `link lemma_11_4_modules`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- All procedures of Korhonen's Lemma 11.4 beyond `arrayMod`, `stackMod`, `Wram.incMod`,
`Wram.compMod`, `Flow.flowMod`, `hgOpsMod`, and `connChipSeedMod`, with one entry per name. -/
def connChipDecompMod : Module String :=
  ⟨[("sbdInit", fun idx => sbdInit (idx "hgInit")),
    ("affWrite", fun _ => affWrite),
    ("dwCollect", fun _ => dwCollect),
    ("sbdMapGlobList", fun _ => sbdMapGlobList),
    ("sbdAddAdhList", fun _ => sbdAddAdhList),
    ("connChipHGEnd", fun _ => connChipHGEnd),
    ("connChipParentEdge", fun _ => connChipParentEdge),
    ("connChipCollectTorso", fun idx => connChipCollectTorso (idx "dwCollect")
      (idx "connChipParentEdge")),
    ("connChipCopyIncCapacity", fun _ => connChipCopyIncCapacity),
    ("connChipContractCompl", fun idx => connChipContractCompl (idx "hgComputeBd")
      (idx "hgMarkCompact") (idx "hgInit") (idx "hgAddEdge") (idx "hgCopyEdgeMapped")
      (idx "hgAddMappedList") (idx "hgClearMarks")),
    ("connChipCopyEdges", fun idx => connChipCopyEdges (idx "connChipContractCompl")
      (idx "hgDelEdge")),
    ("connChipCopyLocal", fun idx => connChipCopyLocal (idx "connChipCopyEdges")),
    ("connChipInitLocal", fun idx => connChipInitLocal (idx "connChipCopyIncCapacity")
      (idx "connChipCopyLocal")),
    ("connChipMapEdges", fun idx => connChipMapEdges (idx "sbdMapGlobList")),
    ("connChipPrepareTorso", fun idx => connChipPrepareTorso (idx "connChipCollectTorso")
      (idx "connChipInitLocal")),
    ("connChipPrepareNext", fun idx => connChipPrepareNext (idx "connChipPrepareTorso")
      (idx "connChipHGEnd")),
    ("tdsStarNodes", fun idx => tdsStarNodes (idx "affWrite")),
    ("tdsStarHalves", fun idx => tdsStarHalves (idx "affWrite")),
    ("tdsStarArr", fun idx => tdsStarArr (idx "affWrite") (idx "tdsStarNodes")
      (idx "tdsStarHalves")),
    ("connChipStarArraysInit", fun idx => connChipStarArraysInit (idx "tdsStarArr")
      (idx "copySlice")),
    ("connChipStarBoundary", fun idx => connChipStarBoundary (idx "hgComputeBd")),
    ("connChipStarInstall", fun idx => connChipStarInstall (idx "hgAddEdge") (idx "hgAddIncList")
      (idx "sbdMapGlobList") (idx "sbdAddAdhList")),
    ("connChipStarFinish", fun _ => connChipStarFinish),
    ("connChipStarLoop", fun idx => connChipStarLoop (idx "connChipStarBoundary")
      (idx "connChipStarInstall")),
    ("connChipStarInit", fun idx => connChipStarInit (idx "connChipStarArraysInit")
      (idx "connChipStarLoop") (idx "connChipStarFinish")),
    ("connChipStarBuild", fun idx => connChipStarBuild (idx "connChipStarInit")),
    ("connChipStarAlloc", fun idx => connChipStarAlloc (idx "sbdInit") (idx "connChipStarBuild")),
    ("connChipPrepareStar", fun idx => connChipPrepareStar (idx "connChipPrepareNext")
      (idx "connChipStarAlloc")),
    ("connChipInitLabels", fun idx => connChipInitLabels (idx "affWrite")),
    ("connChipChild", fun idx => connChipChild (idx "connChipContractCompl") (idx "connChipHGEnd")),
    ("connChipContractLocal", fun idx => connChipContractLocal (idx "hgContractInPlace")),
    ("sbdCheckParMoved", fun _ => sbdCheckParMoved),
    ("sbdLinkHalf", fun _ => sbdLinkHalf),
    ("sbdUnlinkHalf", fun _ => sbdUnlinkHalf),
    ("sbdCopyEdgeGlob", fun idx => sbdCopyEdgeGlob (idx "hgAddInc")),
    ("sbdClearGlobMarks", fun _ => sbdClearGlobMarks),
    ("sbdSplitFinalize", fun _ => sbdSplitFinalize),
    ("sbdSplitSetupArena", fun idx => sbdSplitSetupArena (idx "hgAddEdge") (idx "hgAddIncList")
      (idx "sbdCopyEdgeGlob")),
    ("sbdSplitSetup", fun idx => sbdSplitSetup (idx "hgComputeBd") (idx "sbdMapGlobList")
      (idx "sbdAddAdhList") (idx "sbdLinkHalf") (idx "sbdSplitSetupArena")),
    ("sbdSplitMoveLoop", fun idx => sbdSplitMoveLoop (idx "sbdCheckParMoved") (idx "hgAddEdge")
      (idx "sbdCopyEdgeGlob") (idx "sbdUnlinkHalf") (idx "sbdLinkHalf") (idx "hgDelEdge")),
    ("sbdSplit", fun idx => sbdSplit (idx "sbdSplitSetup") (idx "sbdSplitMoveLoop")
      (idx "sbdClearGlobMarks") (idx "sbdSplitFinalize")),
    ("connChipSplitInverse", fun _ => connChipSplitInverse),
    ("connChipSplitLabels", fun idx => connChipSplitLabels (idx "copySlice")
      (idx "connChipSplitInverse")),
    ("connChipSplitStep", fun idx => connChipSplitStep (idx "sbdSplit")
      (idx "connChipSplitLabels")),
    ("connChipFront", fun _ => connChipFront),
    ("connChipCurrent", fun _ => connChipCurrent),
    ("connChipFrontCurrent", fun idx => connChipFrontCurrent (idx "connChipFront")
      (idx "connChipCurrent")),
    ("connChipEnqueue", fun idx => connChipEnqueue (idx "enqueue")),
    ("connChipDequeue", fun idx => connChipDequeue (idx "dequeue")),
    ("connChipEnqueueEdges", fun idx => connChipEnqueueEdges (idx "connChipEnqueue")),
    ("connChipCopyList", fun _ => connChipCopyList),
    ("connChipFrontWrap", fun idx => connChipFrontWrap (idx "connChipFrontCurrent")),
    ("connChipSeedWrap", fun idx => connChipSeedWrap (idx "connChipSeed")),
    ("connChipDoSplit", fun idx => connChipDoSplit (idx "connChipCopyList")
      (idx "connChipCopyIncCapacity") (idx "connChipMapEdges") (idx "connChipChild")
      (idx "connChipContractLocal") (idx "connChipSplitStep") (idx "connChipEnqueue")
      (idx "connChipEnqueueEdges")),
    ("connChipLoopStep", fun idx => connChipLoopStep (idx "queueSize") (idx "connChipFrontWrap")
      (idx "connChipDequeue") (idx "connChipSeedWrap") (idx "connChipDoSplit")),
    ("connChipLoop", fun idx => connChipLoop (idx "connChipLoopStep")),
    ("connChipChoose", fun _ => connChipChoose),
    ("connChipCalcGeom", fun idx => connChipCalcGeom (idx "lcPow") (idx "connChipChoose")),
    ("connChipClampVGlob", fun _ => connChipClampVGlob),
    ("connChipPostLayoutA", fun idx => connChipPostLayoutA (idx "queueNew")),
    ("connChipPostLayoutB", fun _ => connChipPostLayoutB),
    ("connChipPostLayout", fun idx => connChipPostLayout (idx "connChipPostLayoutA")
      (idx "connChipPostLayoutB")),
    ("connChipPostSetup", fun idx => connChipPostSetup (idx "connChipInitLabels")
      (idx "connChipEnqueueEdges")),
    ("connChipPostRun", fun idx => connChipPostRun (idx "connChipLoop") (idx "connChipClampVGlob")),
    ("connChipRunFromStar", fun idx => connChipRunFromStar (idx "connChipPostLayout")
      (idx "connChipPostSetup") (idx "connChipPostRun")),
    ("connChipDecompMeta", fun idx => connChipDecompMeta (idx "connChipCalcGeom")),
    ("connChipDecompPrep", fun idx => connChipDecompPrep (idx "connChipPrepareStar")
      (idx "connChipHGEnd")),
    ("connChipDecomp", fun idx => connChipDecomp (idx "connChipDecompMeta")
      (idx "connChipDecompPrep") (idx "connChipRunFromStar"))]⟩

theorem connChipDecompMod_noRand : connChipDecompMod.NoRand := by
  wram_no_rand

private lemma decomp_prepareStar_placed {prog : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed prog idx) (hhg : hgOpsMod.Placed prog idx)
    (hp : connChipDecompMod.Placed prog idx) :
    connChipPrepareStarMod.Placed prog idx := by
  intro n b hb
  simp only [connChipPrepareStarMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl, rfl⟩
  · exact hp.get (n := "connChipPrepareStar") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipInitLabels") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipPrepareNext") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipHGEnd") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipPrepareTorso") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipCollectTorso") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "dwCollect") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipParentEdge") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipInitLocal") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipCopyLocal") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipCopyEdges") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipMapEdges") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "sbdMapGlobList") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipCopyIncCapacity") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipContractCompl") (by unfold connChipDecompMod; wram_module_mem)
  · exact hhg.get (n := "hgDelEdge") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgMarkCompact") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgInit") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgAddEdge") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgCopyEdgeMapped") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgAddMappedList") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgAddInc") (by unfold hgOpsMod; wram_module_mem)
  · exact hhg.get (n := "hgUnlinkSlot") (by unfold hgOpsMod; wram_module_mem)
  · exact hp.get (n := "connChipStarArraysInit") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "tdsStarArr") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "tdsStarNodes") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "tdsStarHalves") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "affWrite") (by unfold connChipDecompMod; wram_module_mem)
  · exact arrayMod_get harr (n := "copySlice") (by first | mem_step | simp [arrayMod])
  · exact hp.get (n := "connChipStarBoundary") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipStarInstall") (by unfold connChipDecompMod; wram_module_mem)
  · exact hhg.get (n := "hgAddIncList") (by unfold hgOpsMod; wram_module_mem)
  · exact hp.get (n := "sbdAddAdhList") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipStarFinish") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipStarLoop") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipStarInit") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipStarBuild") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "connChipStarAlloc") (by unfold connChipDecompMod; wram_module_mem)
  · exact hp.get (n := "sbdInit") (by unfold connChipDecompMod; wram_module_mem)

local macro "lmod" h:ident m:ident n:str : term =>
  `(($h).get (n := $n) (by unfold $m; wram_module_mem))

/-- Linked `sbdSplit` (reused by `ML44Mod` and `Thm12Link`). -/
lemma decomp_sbdSplit_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hhg : hgOpsMod.Placed prog idx) (hp : connChipDecompMod.Placed prog idx) :
    Meets w prog (idx "sbdSplit") ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200) := by
  have hI := hgAddInc_meets (w := w) (lmod hhg hgOpsMod "hgAddInc")
  have hE := hgAddEdge_meets (w := w) (lmod hhg hgOpsMod "hgAddEdge")
  have hL := hgAddIncList_meets (lmod hhg hgOpsMod "hgAddIncList") hI
  have hBd := hgComputeBd_meets (lmod hhg hgOpsMod "hgComputeBd")
    (hgMarkEdge_meets (w := w) (lmod hhg hgOpsMod "hgMarkEdge"))
    (hgCollectBd_meets (w := w) (lmod hhg hgOpsMod "hgCollectBd"))
  have hDel := hgDelEdge_meets (lmod hhg hgOpsMod "hgDelEdge")
    (hgUnlinkSlot_meets (w := w) (lmod hhg hgOpsMod "hgUnlinkSlot"))
  have hLink := sbdLinkHalf_meets (w := w) (lmod hp connChipDecompMod "sbdLinkHalf")
  have hCopy := sbdCopyEdgeGlob_meets (lmod hp connChipDecompMod "sbdCopyEdgeGlob") hI
  have hSetup := sbdSplitSetup_meets (lmod hp connChipDecompMod "sbdSplitSetup") hBd
    (sbdMapGlobList_meets (w := w) (lmod hp connChipDecompMod "sbdMapGlobList"))
    (sbdAddAdhList_meets (w := w) (lmod hp connChipDecompMod "sbdAddAdhList")) hLink
    (sbdSplitSetupArena_meets (lmod hp connChipDecompMod "sbdSplitSetupArena") hE hL hCopy)
  have hLoop := sbdSplitMoveLoop_meets (lmod hp connChipDecompMod "sbdSplitMoveLoop")
    (sbdCheckParMoved_meets (w := w) (lmod hp connChipDecompMod "sbdCheckParMoved")) hE hCopy
    (sbdUnlinkHalf_meets (w := w) (lmod hp connChipDecompMod "sbdUnlinkHalf")) hLink hDel
  exact sbdSplit_meets (lmod hp connChipDecompMod "sbdSplit") hSetup hLoop
    (sbdClearGlobMarks_meets (w := w) (lmod hp connChipDecompMod "sbdClearGlobMarks"))
    (sbdSplitFinalize_meets (w := w) (lmod hp connChipDecompMod "sbdSplitFinalize"))

private lemma decomp_split_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed prog idx) (hhg : hgOpsMod.Placed prog idx)
    (hp : connChipDecompMod.Placed prog idx) :
    Meets w prog (idx "connChipChild") ((connChipChildSpec w).withCost fun x _ =>
      1100 * edgeSetWork x.S.toHGraph x.C + 1000) ∧
    Meets w prog (idx "connChipContractLocal") ((connChipContractLocalSpec w).withCost fun x _ =>
      700 * edgeSetWork x.S.toHGraph x.C + 500) ∧
    Meets w prog (idx "connChipSplitStep") ((connChipSplitStepSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.S.hg.toHGraph x.C + 100 * x.C.length + 3200) := by
  have hI := hgAddInc_meets (w := w) (lmod hhg hgOpsMod "hgAddInc")
  have hE := hgAddEdge_meets (w := w) (lmod hhg hgOpsMod "hgAddEdge")
  have hL := hgAddIncList_meets (lmod hhg hgOpsMod "hgAddIncList") hI
  have hBd := hgComputeBd_meets (lmod hhg hgOpsMod "hgComputeBd")
    (hgMarkEdge_meets (w := w) (lmod hhg hgOpsMod "hgMarkEdge"))
    (hgCollectBd_meets (w := w) (lmod hhg hgOpsMod "hgCollectBd"))
  have hDel := hgDelEdge_meets (lmod hhg hgOpsMod "hgDelEdge")
    (hgUnlinkSlot_meets (w := w) (lmod hhg hgOpsMod "hgUnlinkSlot"))
  have hCompl := connChipContractCompl_meets (lmod hp connChipDecompMod "connChipContractCompl")
    hBd (hgMarkCompact_meets (w := w) (lmod hhg hgOpsMod "hgMarkCompact"))
    (hgInit_meets (w := w) (lmod hhg hgOpsMod "hgInit")) hE
    (hgCopyEdgeMapped_meets (lmod hhg hgOpsMod "hgCopyEdgeMapped") hI)
    (hgAddMappedList_meets (lmod hhg hgOpsMod "hgAddMappedList") hI)
    (hgClearMarks_meets (w := w) (lmod hhg hgOpsMod "hgClearMarks"))
  have hChild := connChipChild_meets (lmod hp connChipDecompMod "connChipChild") hCompl
    (connChipHGEnd_store_meets (w := w) (lmod hp connChipDecompMod "connChipHGEnd"))
  have hContr := connChipContractLocal_meets (lmod hp connChipDecompMod "connChipContractLocal")
    (connChipContractKeep_meets (lmod hhg hgOpsMod "hgContractInPlace") hBd hDel hE hL)
  have hLab := connChipSplitLabels_meets (lmod hp connChipDecompMod "connChipSplitLabels")
    (copySlice_meets (w := w) (arrayMod_get harr (n := "copySlice") (by first | mem_step | simp [arrayMod])))
    (connChipSplitInverse_meets (w := w) (lmod hp connChipDecompMod "connChipSplitInverse"))
  exact ⟨hChild, hContr, connChipSplitStep_meets (lmod hp connChipDecompMod "connChipSplitStep")
    (decomp_sbdSplit_meets hhg hp) hLab⟩

private lemma decomp_parts_meets {w : ℕ} {prog : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed prog idx) (hstk : stackMod.Placed prog idx)
    (hinc : MinorDecomp.Wram.incMod.Placed prog idx) (hcomp : MinorDecomp.Wram.compMod.Placed prog idx)
    (hfl : Flow.flowMod.Placed prog idx) (hhg : hgOpsMod.Placed prog idx)
    (hseed : connChipSeedMod.Placed prog idx) (hp : connChipDecompMod.Placed prog idx) :
    Meets w prog (idx "connChipDecompMeta") ((connChipDecompMetaSpec w).withCost fun x _ =>
      20 * x.1.r + 80 * x.1.kB + 750) ∧
    Meets w prog (idx "connChipDecompPrep") ((connChipDecompPrepSpec w).withCost fun x _ =>
      4000 * x.1.S_src.nSize.getD x.1.t 0 + 7700) ∧
    Meets w prog (idx "connChipRunFromStar") ((connChipRunFromStarSpec w).withCost fun x _ =>
      connChipRunFromStarCost x.s x.kB x.r x.x.prep.init.C.length x.x.capV) := by
  have hPrep := connChipDecompPrep_meets (lmod hp connChipDecompMod "connChipDecompPrep")
    (connChipPrepareStarMod_meets (w := w) (decomp_prepareStar_placed harr hhg hp))
    (connChipHGEnd_store_meets (w := w) (lmod hp connChipDecompMod "connChipHGEnd"))
  have hMeta := connChipDecompMeta_meets (lmod hp connChipDecompMod "connChipDecompMeta")
    (connChipCalcGeom_meets (lmod hp connChipDecompMod "connChipCalcGeom")
      (lcPow_meets (w := w) (lmod hseed connChipSeedMod "lcPow"))
      (connChipChoose_meets (w := w) (lmod hp connChipDecompMod "connChipChoose")))
  have hLay := connChipPostLayout_meets (lmod hp connChipDecompMod "connChipPostLayout")
    (connChipPostLayoutA_meets (lmod hp connChipDecompMod "connChipPostLayoutA")
      (queueNew_meets (w := w) (lmod hstk stackMod "queueNew")))
    (connChipPostLayoutB_meets (w := w) (lmod hp connChipDecompMod "connChipPostLayoutB"))
  have hCCEnq := connChipEnqueue_meets (lmod hp connChipDecompMod "connChipEnqueue")
    (enqueue_meets (w := w) (lmod hstk stackMod "enqueue"))
  have hEnqEdges := connChipEnqueueEdges_meets (lmod hp connChipDecompMod "connChipEnqueueEdges") hCCEnq
  have hSetup := connChipPostSetup_meets (lmod hp connChipDecompMod "connChipPostSetup")
    (connChipInitLabels_meets (lmod hp connChipDecompMod "connChipInitLabels")
      (affWrite_meets (w := w) (lmod hp connChipDecompMod "affWrite"))) hEnqEdges
  have hFW := connChipFrontWrap_meets (lmod hp connChipDecompMod "connChipFrontWrap")
    (connChipFrontCurrent_meets (lmod hp connChipDecompMod "connChipFrontCurrent")
      (connChipFront_meets (w := w) (lmod hp connChipDecompMod "connChipFront"))
      (connChipCurrent_meets (w := w) (lmod hp connChipDecompMod "connChipCurrent")))
  have ⟨hChild, hContr, hSplit⟩ := decomp_split_meets (w := w) harr hhg hp
  have hDoSplit := connChipDoSplit_meets (lmod hp connChipDecompMod "connChipDoSplit")
    (connChipCopyList_meets (w := w) (lmod hp connChipDecompMod "connChipCopyList"))
    (connChipCopyIncCapacity_meets (w := w) (lmod hp connChipDecompMod "connChipCopyIncCapacity"))
    (connChipMapEdges_meets (lmod hp connChipDecompMod "connChipMapEdges")
      (sbdMapGlobList_meets (w := w) (lmod hp connChipDecompMod "sbdMapGlobList")))
    hChild hContr hSplit hCCEnq hEnqEdges
  have hLStep := connChipLoopStep_meets (lmod hp connChipDecompMod "connChipLoopStep")
    (queueSize_meets (w := w) (lmod hstk stackMod "queueSize")) hFW
    (connChipDequeue_meets (lmod hp connChipDecompMod "connChipDequeue")
      (dequeue_meets (w := w) (lmod hstk stackMod "dequeue")))
    (connChipSeedWrap_meets (lmod hp connChipDecompMod "connChipSeedWrap")
      (connChipSeedMod_meets hw harr hstk hinc hcomp hfl hhg hseed)) hDoSplit
  have hPRun := connChipPostRun_meets (lmod hp connChipDecompMod "connChipPostRun")
    (connChipLoop_meets (lmod hp connChipDecompMod "connChipLoop") hLStep)
    (connChipClampVGlob_meets (w := w) (lmod hp connChipDecompMod "connChipClampVGlob"))
  exact ⟨hMeta, hPrep, connChipRunFromStar_meets (lmod hp connChipDecompMod "connChipRunFromStar") hLay hSetup hPRun⟩

/-- **Korhonen, Lemma 11.4 (`lem:algfromunbrtotangunbr`)**, fully linked in every program placing
`connChipDecompMod` with its 7 dependency modules. -/
theorem connChipDecompMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed prog idx) (hstk : stackMod.Placed prog idx)
    (hinc : MinorDecomp.Wram.incMod.Placed prog idx) (hcomp : MinorDecomp.Wram.compMod.Placed prog idx)
    (hfl : Flow.flowMod.Placed prog idx) (hhg : hgOpsMod.Placed prog idx)
    (hseed : connChipSeedMod.Placed prog idx) (hp : connChipDecompMod.Placed prog idx) :
    Meets w prog (idx "connChipDecomp") ((connChipDecompSpec w).withCost fun I _ =>
      connChipDecompCost I.s I.kB I.r (I.S_src.nDeg.getD I.t 0) (I.S_src.nSize.getD I.t 0)) := by
  have ⟨hMeta, hPrep, hRunStar⟩ := decomp_parts_meets hw harr hstk hinc hcomp hfl hhg hseed hp
  exact connChipDecomp_meets (lmod hp connChipDecompMod "connChipDecomp") hMeta hPrep hRunStar

/-! ## Concrete linked deterministic Word-RAM program for Lemma 11.4 -/

/-- The 8 pairwise-disjoint modules forming the complete deterministic program for Lemma 11.4. -/
def lemma_11_4_modules : List (Module String) :=
  [arrayMod, stackMod, MinorDecomp.Wram.incMod, MinorDecomp.Wram.compMod,
   Flow.flowMod, hgOpsMod, connChipSeedMod, connChipDecompMod]

end MinorDecomp
