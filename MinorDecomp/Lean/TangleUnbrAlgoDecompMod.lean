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
  · exact arrayMod_get harr (n := "copySlice") (by simp [arrayMod])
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

private lemma decomp_split_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed prog idx) (hhg : hgOpsMod.Placed prog idx)
    (hp : connChipDecompMod.Placed prog idx) :
    Meets w prog (idx "connChipChild") ((connChipChildSpec w).withCost fun x _ =>
      1100 * edgeSetWork x.S.toHGraph x.C + 1000) ∧
    Meets w prog (idx "connChipContractLocal") ((connChipContractLocalSpec w).withCost fun x _ =>
      700 * edgeSetWork x.S.toHGraph x.C + 500) ∧
    Meets w prog (idx "connChipSplitStep") ((connChipSplitStepSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.S.hg.toHGraph x.C + 100 * x.C.length + 3200) := by
  have hps := decomp_prepareStar_placed harr hhg hp
  have hI := hgAddInc_meets (w := w) (hhg.get (n := "hgAddInc") (by unfold hgOpsMod; wram_module_mem))
  have hE := hgAddEdge_meets (w := w) (hhg.get (n := "hgAddEdge") (by unfold hgOpsMod; wram_module_mem))
  have hL := hgAddIncList_meets (hhg.get (n := "hgAddIncList") (by unfold hgOpsMod; wram_module_mem)) hI
  have hMark := hgMarkEdge_meets (w := w) (hhg.get (n := "hgMarkEdge") (by unfold hgOpsMod; wram_module_mem))
  have hCol := hgCollectBd_meets (w := w) (hhg.get (n := "hgCollectBd") (by unfold hgOpsMod; wram_module_mem))
  have hBd := hgComputeBd_meets (hhg.get (n := "hgComputeBd") (by unfold hgOpsMod; wram_module_mem)) hMark hCol
  have hUnl := hgUnlinkSlot_meets (w := w) (hhg.get (n := "hgUnlinkSlot") (by unfold hgOpsMod; wram_module_mem))
  have hDel := hgDelEdge_meets (hhg.get (n := "hgDelEdge") (by unfold hgOpsMod; wram_module_mem)) hUnl
  have hMc := hgMarkCompact_meets (w := w) (hhg.get (n := "hgMarkCompact") (by unfold hgOpsMod; wram_module_mem))
  have hInit := hgInit_meets (w := w) (hhg.get (n := "hgInit") (by unfold hgOpsMod; wram_module_mem))
  have hCem := hgCopyEdgeMapped_meets (hhg.get (n := "hgCopyEdgeMapped") (by unfold hgOpsMod; wram_module_mem)) hI
  have hAml := hgAddMappedList_meets (hhg.get (n := "hgAddMappedList") (by unfold hgOpsMod; wram_module_mem)) hI
  have hClr := hgClearMarks_meets (w := w) (hhg.get (n := "hgClearMarks") (by unfold hgOpsMod; wram_module_mem))
  have hCompl := connChipContractCompl_meets
    (hp.get (n := "connChipContractCompl") (by unfold connChipDecompMod; wram_module_mem))
    hBd hMc hInit hE hCem hAml hClr
  have hEnd := connChipHGEnd_store_meets (w := w)
    (hp.get (n := "connChipHGEnd") (by unfold connChipDecompMod; wram_module_mem))
  have hChild := connChipChild_meets
    (hp.get (n := "connChipChild") (by unfold connChipDecompMod; wram_module_mem)) hCompl hEnd
  have hKeep := connChipContractKeep_meets
    (hhg.get (n := "hgContractInPlace") (by unfold hgOpsMod; wram_module_mem)) hBd hDel hE hL
  have hContr := connChipContractLocal_meets
    (hp.get (n := "connChipContractLocal") (by unfold connChipDecompMod; wram_module_mem)) hKeep
  have hMap := sbdMapGlobList_meets (w := w)
    (hp.get (n := "sbdMapGlobList") (by unfold connChipDecompMod; wram_module_mem))
  have hAdh := sbdAddAdhList_meets (w := w)
    (hp.get (n := "sbdAddAdhList") (by unfold connChipDecompMod; wram_module_mem))
  have hLink := sbdLinkHalf_meets (w := w)
    (hp.get (n := "sbdLinkHalf") (by unfold connChipDecompMod; wram_module_mem))
  have hUnlink := sbdUnlinkHalf_meets (w := w)
    (hp.get (n := "sbdUnlinkHalf") (by unfold connChipDecompMod; wram_module_mem))
  have hCopy := sbdCopyEdgeGlob_meets
    (hp.get (n := "sbdCopyEdgeGlob") (by unfold connChipDecompMod; wram_module_mem)) hI
  have hArena := sbdSplitSetupArena_meets
    (hp.get (n := "sbdSplitSetupArena") (by unfold connChipDecompMod; wram_module_mem)) hE hL hCopy
  have hSetup := sbdSplitSetup_meets
    (hp.get (n := "sbdSplitSetup") (by unfold connChipDecompMod; wram_module_mem)) hBd hMap hAdh hLink hArena
  have hCheck := sbdCheckParMoved_meets (w := w)
    (hp.get (n := "sbdCheckParMoved") (by unfold connChipDecompMod; wram_module_mem))
  have hLoop := sbdSplitMoveLoop_meets
    (hp.get (n := "sbdSplitMoveLoop") (by unfold connChipDecompMod; wram_module_mem))
    hCheck hE hCopy hUnlink hLink hDel
  have hClear := sbdClearGlobMarks_meets (w := w)
    (hp.get (n := "sbdClearGlobMarks") (by unfold connChipDecompMod; wram_module_mem))
  have hFinish := sbdSplitFinalize_meets (w := w)
    (hp.get (n := "sbdSplitFinalize") (by unfold connChipDecompMod; wram_module_mem))
  have hSplit := sbdSplit_meets
    (hp.get (n := "sbdSplit") (by unfold connChipDecompMod; wram_module_mem)) hSetup hLoop hClear hFinish
  have hCS := copySlice_meets (w := w) (arrayMod_get harr (n := "copySlice") (by simp [arrayMod]))
  have hInv := connChipSplitInverse_meets (w := w)
    (hp.get (n := "connChipSplitInverse") (by unfold connChipDecompMod; wram_module_mem))
  have hLab := connChipSplitLabels_meets
    (hp.get (n := "connChipSplitLabels") (by unfold connChipDecompMod; wram_module_mem)) hCS hInv
  have hStep := connChipSplitStep_meets
    (hp.get (n := "connChipSplitStep") (by unfold connChipDecompMod; wram_module_mem)) hSplit hLab
  exact ⟨hChild, hContr, hStep⟩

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
  have hps := decomp_prepareStar_placed harr hhg hp
  have hPrepStar := connChipPrepareStarMod_meets (w := w) hps
  have hEnd := connChipHGEnd_store_meets (w := w)
    (hp.get (n := "connChipHGEnd") (by unfold connChipDecompMod; wram_module_mem))
  have hPrep := connChipDecompPrep_meets
    (hp.get (n := "connChipDecompPrep") (by unfold connChipDecompMod; wram_module_mem)) hPrepStar hEnd
  have hPow := lcPow_meets (w := w) (hseed.get (n := "lcPow") (by unfold connChipSeedMod; wram_module_mem))
  have hChoose := connChipChoose_meets (w := w)
    (hp.get (n := "connChipChoose") (by unfold connChipDecompMod; wram_module_mem))
  have hGeom := connChipCalcGeom_meets
    (hp.get (n := "connChipCalcGeom") (by unfold connChipDecompMod; wram_module_mem)) hPow hChoose
  have hMeta := connChipDecompMeta_meets
    (hp.get (n := "connChipDecompMeta") (by unfold connChipDecompMod; wram_module_mem)) hGeom
  have hqNew := queueNew_meets (w := w)
    (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by simp [stackMod]))
  have hqSize := queueSize_meets (w := w)
    (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by simp [stackMod]))
  have hEnq := enqueue_meets (w := w)
    (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by simp [stackMod]))
  have hDeq := dequeue_meets (w := w)
    (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by simp [stackMod]))
  have hLayA := connChipPostLayoutA_meets
    (hp.get (n := "connChipPostLayoutA") (by unfold connChipDecompMod; wram_module_mem)) hqNew
  have hLayB := connChipPostLayoutB_meets (w := w)
    (hp.get (n := "connChipPostLayoutB") (by unfold connChipDecompMod; wram_module_mem))
  have hLay := connChipPostLayout_meets
    (hp.get (n := "connChipPostLayout") (by unfold connChipDecompMod; wram_module_mem)) hLayA hLayB
  have hAff := affWrite_meets (w := w)
    (hp.get (n := "affWrite") (by unfold connChipDecompMod; wram_module_mem))
  have hInitLab := connChipInitLabels_meets
    (hp.get (n := "connChipInitLabels") (by unfold connChipDecompMod; wram_module_mem)) hAff
  have hCCEnq := connChipEnqueue_meets
    (hp.get (n := "connChipEnqueue") (by unfold connChipDecompMod; wram_module_mem)) hEnq
  have hCCDeq := connChipDequeue_meets
    (hp.get (n := "connChipDequeue") (by unfold connChipDecompMod; wram_module_mem)) hDeq
  have hEnqEdges := connChipEnqueueEdges_meets
    (hp.get (n := "connChipEnqueueEdges") (by unfold connChipDecompMod; wram_module_mem)) hCCEnq
  have hSetup := connChipPostSetup_meets
    (hp.get (n := "connChipPostSetup") (by unfold connChipDecompMod; wram_module_mem)) hInitLab hEnqEdges
  have hFront := connChipFront_meets (w := w)
    (hp.get (n := "connChipFront") (by unfold connChipDecompMod; wram_module_mem))
  have hCurr := connChipCurrent_meets (w := w)
    (hp.get (n := "connChipCurrent") (by unfold connChipDecompMod; wram_module_mem))
  have hFC := connChipFrontCurrent_meets
    (hp.get (n := "connChipFrontCurrent") (by unfold connChipDecompMod; wram_module_mem)) hFront hCurr
  have hFW := connChipFrontWrap_meets
    (hp.get (n := "connChipFrontWrap") (by unfold connChipDecompMod; wram_module_mem)) hFC
  have hSeed := connChipSeedMod_meets hw harr hstk hinc hcomp hfl hhg hseed
  have hSW := connChipSeedWrap_meets
    (hp.get (n := "connChipSeedWrap") (by unfold connChipDecompMod; wram_module_mem)) hSeed
  have hCL := connChipCopyList_meets (w := w)
    (hp.get (n := "connChipCopyList") (by unfold connChipDecompMod; wram_module_mem))
  have hCap := connChipCopyIncCapacity_meets (w := w)
    (hp.get (n := "connChipCopyIncCapacity") (by unfold connChipDecompMod; wram_module_mem))
  have hMapGlob := sbdMapGlobList_meets (w := w)
    (hp.get (n := "sbdMapGlobList") (by unfold connChipDecompMod; wram_module_mem))
  have hMapE := connChipMapEdges_meets
    (hp.get (n := "connChipMapEdges") (by unfold connChipDecompMod; wram_module_mem)) hMapGlob
  have ⟨hChild, hContr, hSplit⟩ := decomp_split_meets (w := w) harr hhg hp
  have hDoSplit := connChipDoSplit_meets
    (hp.get (n := "connChipDoSplit") (by unfold connChipDecompMod; wram_module_mem))
    hCL hCap hMapE hChild hContr hSplit hCCEnq hEnqEdges
  have hLStep := connChipLoopStep_meets
    (hp.get (n := "connChipLoopStep") (by unfold connChipDecompMod; wram_module_mem))
    hqSize hFW hCCDeq hSW hDoSplit
  have hLoop := connChipLoop_meets
    (hp.get (n := "connChipLoop") (by unfold connChipDecompMod; wram_module_mem)) hLStep
  have hClamp := connChipClampVGlob_meets (w := w)
    (hp.get (n := "connChipClampVGlob") (by unfold connChipDecompMod; wram_module_mem))
  have hPRun := connChipPostRun_meets
    (hp.get (n := "connChipPostRun") (by unfold connChipDecompMod; wram_module_mem)) hLoop hClamp
  have hRunStar := connChipRunFromStar_meets
    (hp.get (n := "connChipRunFromStar") (by unfold connChipDecompMod; wram_module_mem))
    hLay hSetup hPRun
  exact ⟨hMeta, hPrep, hRunStar⟩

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
  exact connChipDecomp_meets
    (hp.get (n := "connChipDecomp") (by unfold connChipDecompMod; wram_module_mem))
    hMeta hPrep hRunStar

/-! ## Concrete linked deterministic Word-RAM program for Lemma 11.4 -/

/-- The 8 pairwise-disjoint modules forming the complete deterministic program for Lemma 11.4. -/
def lemma_11_4_modules : List (Module String) :=
  [arrayMod, stackMod, MinorDecomp.Wram.incMod, MinorDecomp.Wram.compMod,
   Flow.flowMod, hgOpsMod, connChipSeedMod, connChipDecompMod]

end MinorDecomp
