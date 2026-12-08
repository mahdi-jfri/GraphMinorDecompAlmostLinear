module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareNext
public import MinorDecomp.Lean.TangleUnbrAlgoMapEdges
public import MinorDecomp.Lean.TangleUnbrAlgoCopyRoom
public import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Linking independent torso-store initialization

This module links the local-copy initializer to its reserved complement-copy
loop and the existing boundary, incidence, and deletion programs. Its correctness proof uses the
capacity-preserving complement-copy specification and the label transfer to
obtain the unbreakability and rank required by Lemma 11.4's local test.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The local-store initializer and every procedure that it calls, together
with the label lookup used to send a chip back to the arena. -/
def connChipCopyMod : Module String :=
  ⟨[("connChipPrepareNext", fun idx => connChipPrepareNext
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
    ("hgUnlinkSlot", fun _ => hgUnlinkSlot)]⟩

/-- The complement-copy entry retains its allocated capacities and actual
inverse labels, in linear selected-incidence work. -/
theorem connChipCopyMod_compl_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipContractCompl") ((connChipContractComplSpec w).withCost fun x _ =>
      1100*edgeSetWork x.2.1.toHGraph x.2.2.1+900) := by
  have hInit := hgInit_meets (w := w)
    (hM.get (n := "hgInit") (by unfold connChipCopyMod; wram_module_mem))
  have hAddE := hgAddEdge_meets (w := w)
    (hM.get (n := "hgAddEdge") (by unfold connChipCopyMod; wram_module_mem))
  have hAddI := hgAddInc_meets (w := w)
    (hM.get (n := "hgAddInc") (by unfold connChipCopyMod; wram_module_mem))
  have hMark := hgMarkEdge_meets (w := w)
    (hM.get (n := "hgMarkEdge") (by unfold connChipCopyMod; wram_module_mem))
  have hCollect := hgCollectBd_meets (w := w)
    (hM.get (n := "hgCollectBd") (by unfold connChipCopyMod; wram_module_mem))
  have hBd := hgComputeBd_meets (w := w)
    (hM.get (n := "hgComputeBd") (by unfold connChipCopyMod; wram_module_mem)) hMark hCollect
  have hMk := hgMarkCompact_meets (w := w)
    (hM.get (n := "hgMarkCompact") (by unfold connChipCopyMod; wram_module_mem))
  have hCopy := hgCopyEdgeMapped_meets (w := w)
    (hM.get (n := "hgCopyEdgeMapped") (by unfold connChipCopyMod; wram_module_mem)) hAddI
  have hAddM := hgAddMappedList_meets (w := w)
    (hM.get (n := "hgAddMappedList") (by unfold connChipCopyMod; wram_module_mem)) hAddI
  have hClear := hgClearMarks_meets (w := w)
    (hM.get (n := "hgClearMarks") (by unfold connChipCopyMod; wram_module_mem))
  have hComp := connChipContractCompl_meets
    (hM.get (n := "connChipContractCompl") (by unfold connChipCopyMod; wram_module_mem))
    hBd hMk hInit hAddE hCopy hAddM hClear
  exact hComp

/-- The linked local-copy initializer has its linear cost and returns a
valid independent torso store with the source unbreakability and rank bound. -/
theorem connChipCopyMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipCopyLocal") ((connChipCopyLocalSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.S.hg.toHGraph x.C + 1300) := by
  have hComp := connChipCopyMod_compl_meets (w := w) hM
  have hUnlink := hgUnlinkSlot_meets (w := w)
    (hM.get (n := "hgUnlinkSlot") (by unfold connChipCopyMod; wram_module_mem))
  have hDel := hgDelEdge_meets (w := w)
    (hM.get (n := "hgDelEdge") (by unfold connChipCopyMod; wram_module_mem)) hUnlink
  apply connChipCopyLocal_meets
    (hM.get (n := "connChipCopyLocal") (by unfold connChipCopyMod; wram_module_mem))
  exact connChipCopyEdges_meets
    (hM.get (n := "connChipCopyEdges") (by unfold connChipCopyMod; wram_module_mem)) hComp hDel

/-- The incidence-capacity entry computes the reservation in constant time. -/
theorem connChipCopyMod_capacity_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipCopyIncCapacity")
      ((connChipCopyIncCapacitySpec w).withCost fun _ _ => 20) :=
  connChipCopyIncCapacity_meets
    (hM.get (n := "connChipCopyIncCapacity") (by unfold connChipCopyMod; wram_module_mem))

/-- The linked initializer computes its reservation at run time and then
returns the independent unbreakable torso store. -/
theorem connChipCopyMod_init_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipInitLocal") ((connChipInitLocalSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.S.hg.toHGraph x.C + 1400) :=
  connChipInitLocal_meets
    (hM.get (n := "connChipInitLocal") (by unfold connChipCopyMod; wram_module_mem))
    (connChipCopyMod_capacity_meets hM) (connChipCopyMod_meets hM)

/-- The complete torso-edge list is collected using the existing DLL walk
and the verified parent lookup. -/
theorem connChipCopyMod_collect_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipCollectTorso") ((connChipCollectTorsoSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 200) :=
  connChipCollectTorso_meets
    (hM.get (n := "connChipCollectTorso") (by unfold connChipCopyMod; wram_module_mem))
    (SBDState.dwCollect_meets
      (hM.get (n := "dwCollect") (by unfold connChipCopyMod; wram_module_mem)))
    (connChipParentEdge_meets
      (hM.get (n := "connChipParentEdge") (by unfold connChipCopyMod; wram_module_mem)))

/-- The linked preparation computes the exact torso edge list before
initializing the independent local store. -/
theorem connChipCopyMod_prepare_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipPrepareTorso") ((connChipPrepareTorsoSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.init.S.hg.toHGraph x.init.C + 2000) :=
  connChipPrepareTorso_meets
    (hM.get (n := "connChipPrepareTorso") (by unfold connChipCopyMod; wram_module_mem))
    (connChipCopyMod_collect_meets hM) (connChipCopyMod_init_meets hM)

/-- The linked preparation returns the next allocation address and preserves
an exact, separately reserved tank for the caller's next store. -/
theorem connChipCopyMod_prepareNext_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipCopyMod.Placed prog idx) :
    Meets w prog (idx "connChipPrepareNext")
      ((connChipPrepareNextFrameSpec w).withCost fun x _ =>
        1350 * edgeSetWork x.1.init.S.hg.toHGraph x.1.init.C + 2100) :=
  connChipPrepareNext_frame_meets
    (hM.get (n := "connChipPrepareNext") (by unfold connChipCopyMod; wram_module_mem))
    (connChipCopyMod_prepare_meets hM)
    (connChipHGEnd_store_meets
      (hM.get (n := "connChipHGEnd") (by unfold connChipCopyMod; wram_module_mem)))

end MinorDecomp
