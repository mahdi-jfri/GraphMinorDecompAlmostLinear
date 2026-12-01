module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStar
public import MinorDecomp.Lean.TangleUnbrAlgoInitLabels
public import MinorDecomp.Lean.TangleUnbrAlgoCopyMod
public import MinorDecomp.Lean.TangleUnbrAlgoStarMod

/-!
# Linking torso copying and fresh initial-star construction

This module contains the copying-and-star caller and the callees of both
verified stages. Shared hypergraph procedures occur once. The correctness
and linear selected-torso cost follow from the two linked stage contracts.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Copy one selected torso and build its accurately labelled initial star,
with all called procedures and one entry per procedure name. -/
def connChipPrepareStarMod : Module String :=
  ⟨[("connChipPrepareStar", fun idx => connChipPrepareStar
      (idx "connChipPrepareNext") (idx "connChipStarAlloc")),
    ("connChipInitLabels", fun idx => connChipInitLabels (idx "affWrite")),
    ("connChipPrepareNext", fun idx => connChipPrepareNext
      (idx "connChipPrepareTorso") (idx "connChipHGEnd")),
    ("connChipHGEnd", fun _ => connChipHGEnd),
    ("connChipPrepareTorso", fun idx => connChipPrepareTorso
      (idx "connChipCollectTorso") (idx "connChipInitLocal")),
    ("connChipCollectTorso", fun idx => connChipCollectTorso
      (idx "dwCollect") (idx "connChipParentEdge")),
    ("dwCollect", fun _ => dwCollect),
    ("connChipParentEdge", fun _ => connChipParentEdge),
    ("connChipInitLocal", fun idx => connChipInitLocal
      (idx "connChipCopyIncCapacity") (idx "connChipCopyLocal")),
    ("connChipCopyLocal", fun idx => connChipCopyLocal (idx "connChipCopyEdges")),
    ("connChipCopyEdges", fun idx => connChipCopyEdges (idx "connChipContractCompl") (idx "hgDelEdge")),
    ("connChipMapEdges", fun idx => connChipMapEdges (idx "sbdMapGlobList")),
    ("sbdMapGlobList", fun _ => sbdMapGlobList),
    ("connChipCopyIncCapacity", fun _ => connChipCopyIncCapacity),
    ("connChipContractCompl", fun idx => connChipContractCompl (idx "hgComputeBd") (idx "hgMarkCompact")
      (idx "hgInit") (idx "hgAddEdge") (idx "hgCopyEdgeMapped") (idx "hgAddMappedList")
      (idx "hgClearMarks")),
    ("hgDelEdge", fun idx => hgDelEdge (idx "hgUnlinkSlot")),
    ("hgComputeBd", fun idx => hgComputeBd (idx "hgMarkEdge") (idx "hgCollectBd")),
    ("hgMarkEdge", fun _ => hgMarkEdge),
    ("hgCollectBd", fun _ => hgCollectBd),
    ("hgMarkCompact", fun _ => hgMarkCompact),
    ("hgInit", fun _ => hgInit),
    ("hgAddEdge", fun _ => hgAddEdge),
    ("hgCopyEdgeMapped", fun idx => hgCopyEdgeMapped (idx "hgAddInc")),
    ("hgAddMappedList", fun idx => hgAddMappedList (idx "hgAddInc")),
    ("hgClearMarks", fun _ => hgClearMarks),
    ("hgAddInc", fun _ => hgAddInc),
    ("hgUnlinkSlot", fun _ => hgUnlinkSlot),
    ("connChipStarArraysInit", fun idx => connChipStarArraysInit
      (idx "tdsStarArr") (idx "copySlice")),
    ("tdsStarArr", fun idx => tdsStarArr
      (idx "affWrite") (idx "tdsStarNodes") (idx "tdsStarHalves")),
    ("tdsStarNodes", fun idx => tdsStarNodes (idx "affWrite")),
    ("tdsStarHalves", fun idx => tdsStarHalves (idx "affWrite")),
    ("affWrite", fun _ => affWrite),
    ("copySlice", fun _ => copySlice),
    ("connChipStarBoundary", fun idx => connChipStarBoundary (idx "hgComputeBd")),
    ("connChipStarInstall", fun idx => connChipStarInstall (idx "hgAddEdge")
      (idx "hgAddIncList") (idx "sbdMapGlobList") (idx "sbdAddAdhList")),
    ("hgAddIncList", fun idx => hgAddIncList (idx "hgAddInc")),
    ("sbdAddAdhList", fun _ => sbdAddAdhList),
    ("connChipStarFinish", fun _ => connChipStarFinish),
    ("connChipStarLoop", fun idx => connChipStarLoop
      (idx "connChipStarBoundary") (idx "connChipStarInstall")),
    ("connChipStarInit", fun idx => connChipStarInit
      (idx "connChipStarArraysInit") (idx "connChipStarLoop") (idx "connChipStarFinish")),
    ("connChipStarBuild", fun idx => connChipStarBuild (idx "connChipStarInit")),
    ("connChipStarAlloc", fun idx => connChipStarAlloc (idx "sbdInit") (idx "connChipStarBuild")),
    ("sbdInit", fun idx => sbdInit (idx "hgInit"))]⟩

private theorem copy_placed {prog : Program} {idx : String → ℕ}
    (hM : connChipPrepareStarMod.Placed prog idx) : connChipCopyMod.Placed prog idx := by
  intro n b hb
  simp only [connChipCopyMod,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩
  · exact hM.get (n := "connChipPrepareNext") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipHGEnd") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipPrepareTorso") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipCollectTorso") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "dwCollect") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipParentEdge") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipInitLocal") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipCopyLocal") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipCopyEdges") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipMapEdges") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "sbdMapGlobList") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipCopyIncCapacity") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipContractCompl") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgDelEdge") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgComputeBd") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgMarkEdge") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgCollectBd") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgMarkCompact") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgInit") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgAddEdge") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgCopyEdgeMapped") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgAddMappedList") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgClearMarks") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgAddInc") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgUnlinkSlot") (by unfold connChipPrepareStarMod; wram_module_mem)

private theorem star_placed {prog : Program} {idx : String → ℕ}
    (hM : connChipPrepareStarMod.Placed prog idx) : connChipStarArraysMod.Placed prog idx := by
  intro n b hb
  simp only [connChipStarArraysMod,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩
  · exact hM.get (n := "connChipStarArraysInit") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "tdsStarArr") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "tdsStarNodes") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "tdsStarHalves") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "affWrite") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "copySlice") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarBoundary") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgComputeBd") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgMarkEdge") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgCollectBd") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarInstall") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgAddEdge") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgAddIncList") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgAddInc") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "sbdMapGlobList") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "sbdAddAdhList") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarFinish") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarLoop") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarInit") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarBuild") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "connChipStarAlloc") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "sbdInit") (by unfold connChipPrepareStarMod; wram_module_mem)
  · exact hM.get (n := "hgInit") (by unfold connChipPrepareStarMod; wram_module_mem)

/-- The linked caller's exact copying and initial-star cost. -/
theorem connChipPrepareStarMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipPrepareStarMod.Placed prog idx) :
    Meets w prog (idx "connChipPrepareStar") ((connChipPrepareStarSpec w).withCost fun x _ =>
      1350*edgeSetWork x.1.prep.init.S.hg.toHGraph x.1.prep.init.C +
      2000*(x.1.prep.init.S.torsoHGraph x.1.prep.init.t).size +
      550*x.1.prep.init.C.length +
      60*(x.1.prep.init.S.hg.toHGraph.edgeVerts x.1.prep.init.C.toFinset).card + 6000) :=
  connChipPrepareStar_meets
    (hM.get (n := "connChipPrepareStar") (by unfold connChipPrepareStarMod; wram_module_mem))
    (connChipCopyMod_prepareNext_meets (copy_placed hM))
    (connChipStarArraysMod_alloc_meets (star_placed hM))

end MinorDecomp
