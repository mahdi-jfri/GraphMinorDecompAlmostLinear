module

public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Drivers.SmallSocietyCheck
import MinorDecomp.Drivers.SmallSocietyCellDepth
import MinorDecomp.Drivers.SmallSocietyOwnershipScan
import MinorDecomp.Drivers.SmallSocietyCellLocal
import MinorDecomp.Drivers.SmallSocietyCellMember
import MinorDecomp.Drivers.SmallSocietyCells
import MinorDecomp.Drivers.SmallSocietyDecodedRendition
import MinorDecomp.Drivers.SmallSocietyChecker
import MinorDecomp.Drivers.SmallSocietyCrooked
import MinorDecomp.Drivers.SmallSocietyDecodeMap
import MinorDecomp.Drivers.SmallSocietyDepthSearch
import MinorDecomp.Drivers.SmallSocietyDepthTest
import MinorDecomp.Drivers.SmallSocietyDigits
import MinorDecomp.Drivers.SmallSocietyExistence
import MinorDecomp.Drivers.SmallSocietyFaceDistinct
import MinorDecomp.Drivers.SmallSocietyFaceOrder
import MinorDecomp.Drivers.SmallSocietyFirstAnswer
import MinorDecomp.Drivers.SmallSocietyFlagConnected
import MinorDecomp.Drivers.SmallSocietyFlags
import MinorDecomp.Drivers.SmallSocietyLabels
import MinorDecomp.Drivers.SmallSocietyMapCheck
import MinorDecomp.Drivers.SmallSocietyRenditionResources
import MinorDecomp.Drivers.SmallSocietyPackedCell
import MinorDecomp.Drivers.SmallSocietyOrbits
import MinorDecomp.Drivers.SmallSocietyPackedCells
import MinorDecomp.Drivers.SmallSocietyPathList
import MinorDecomp.Drivers.SmallSocietyProperList
import MinorDecomp.Drivers.SmallSocietyRenditionBound
import MinorDecomp.Drivers.SmallSocietyRenditionLayout
import MinorDecomp.Drivers.SmallSocietySearch
import MinorDecomp.Drivers.SmallSocietySearchTime
import MinorDecomp.Drivers.SmallSocietySegments
import MinorDecomp.Drivers.SmallSocietyTaggedRendition
import MinorDecomp.Drivers.SmallSocietyTaggedTransaction
import MinorDecomp.Drivers.SmallSocietyTransactionCheck
import MinorDecomp.Drivers.SmallSocietyTransactionSegments
import MinorDecomp.Wram.FastNames
import WordRAM.Sep.Tactic
import WordRAM.Std.Array
import WordRAM.Std.Bfs
import WordRAM.Std.Search
import MinorDecomp.Wram.FastArithHook

/-!
# The `SmallSociety` module and contract

Links the exhaustive-search procedure `smallSocietySearch`, the answer checker, and all
sub-procedures into a single deterministic `Module String`, and proves `SmallSocietyContract`
from `CrookedPathsContract` and `CylinderContract`.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram.FastNames

private def smallStdMod : Module String :=
  ⟨[("find", fun _ => WordRAM.Std.find),
    ("fill", fun _ => WordRAM.Std.fill),
    ("copy", fun _ => WordRAM.Std.copy),
    ("bfsScan", fun _ => WordRAM.Std.bfsScan),
    ("bfs", fun i => WordRAM.Std.bfs (i "bfsScan"))]⟩

private def smallTxMod : Module String :=
  ⟨[("checkedListEnd", fun _ => checkedListEnd),
    ("checkedPathEnd", fun i => checkedPathEnd (i "checkedListEnd")),
    ("checkedPathsEnd", fun i => checkedPathsEnd (i "checkedPathEnd")),
    ("checkedTransactionLayout", fun i => checkedTransactionLayout (i "checkedPathsEnd")),
    ("checkedEdgeJoins", fun _ => checkedEdgeJoins),
    ("checkedPathEdges", fun i => checkedPathEdges (i "checkedEdgeJoins")),
    ("checkedVertices", fun i => checkedVertices (i "find")),
    ("checkedGraphPath", fun i => checkedGraphPath (i "checkedVertices") (i "checkedPathEdges")),
    ("checkedPathInterior", fun i => checkedPathInterior (i "find")),
    ("checkedEncodedPath", fun i => checkedEncodedPath (i "checkedGraphPath")
      (i "checkedPathInterior")),
    ("checkedProperPathList", fun i => checkedProperPathList (i "checkedPathEnd")
      (i "checkedEncodedPath")),
    ("copyPathVerticesEnds", fun i => copyPathVerticesEnds (i "copy")),
    ("collectPathArrays", fun i => collectPathArrays (i "checkedPathEnd")
      (i "copyPathVerticesEnds")),
    ("checkedSegmentMember", fun _ => checkedSegmentMember),
    ("checkedSegmentsDisjoint", fun i => checkedSegmentsDisjoint (i "checkedSegmentMember")),
    ("checkedOppositeSegments", fun i => checkedOppositeSegments (i "checkedSegmentMember")),
    ("checkedEveryOpposite", fun i => checkedEveryOpposite (i "checkedOppositeSegments")),
    ("checkedSegmentPair", fun i => checkedSegmentPair (i "checkedSegmentsDisjoint")
      (i "checkedEveryOpposite")),
    ("checkedSegmentWitness", fun i => checkedSegmentWitness (i "checkedSegmentPair")),
    ("scanSegCand", fun i => scanDepthCandidates (i "checkedSegmentWitness")
      (i "advanceDigitArray")),
    ("checkedHasSegments", fun i => checkedHasSegments (i "scanSegCand")),
    ("writeEndPositions", fun i => writeEndPositions (i "find")),
    ("checkedCyclicBetween", fun _ => checkedCyclicBetween),
    ("checkedArcHasEnd", fun i => checkedArcHasEnd (i "checkedCyclicBetween")),
    ("checkedEndsSeparated", fun i => checkedEndsSeparated (i "checkedArcHasEnd")),
    ("checkedCrookedEnds", fun i => checkedCrookedEnds (i "checkedEndsSeparated")),
    ("checkedDecodedCrooked", fun i => checkedDecodedCrooked (i "checkedProperPathList")
      (i "collectPathArrays") (i "checkedVertices") (i "checkedHasSegments")
      (i "writeEndPositions") (i "checkedCrookedEnds")),
    ("checkedTaggedCrooked", fun i => checkedTaggedCrooked (i "checkedTransactionLayout")
      (i "checkedDecodedCrooked"))]⟩

private def smallMapMod : Module String :=
  ⟨[("checkedNodeMapEnd", fun _ => checkedNodeMapEnd),
    ("checkedFlagInvolution", fun _ => checkedFlagInvolution),
    ("checkedFlagPair", fun _ => checkedFlagPair),
    ("checkedFlagOrbit", fun _ => checkedFlagOrbit),
    ("checkedLeastOrbitFlag", fun i => checkedLeastOrbitFlag (i "checkedFlagOrbit")),
    ("checkedFlagOrbitCount", fun i => checkedFlagOrbitCount (i "checkedLeastOrbitFlag")),
    ("checkedSphereEuler", fun i => checkedSphereEuler (i "checkedFlagOrbitCount")),
    ("buildFlagAdjacency", fun _ => buildFlagAdjacency),
    ("checkedFlagDistances", fun i => checkedFlagDistances (i "find")),
    ("checkedFlagConnectivity", fun i => checkedFlagConnectivity (i "buildFlagAdjacency")
      (i "bfs") (i "checkedFlagDistances")),
    ("checkedLocalLabels", fun _ => checkedLocalLabels),
    ("checkedLabelPair", fun i => checkedLabelPair (i "checkedFlagOrbit")),
    ("checkedLabelRow", fun i => checkedLabelRow (i "checkedLabelPair")),
    ("checkedUniqueLabels", fun i => checkedUniqueLabels (i "checkedLabelRow")),
    ("checkedRenditionMap", fun i => checkedRenditionMap (i "checkedFlagInvolution")
      (i "checkedFlagPair") (i "checkedFlagConnectivity") (i "checkedSphereEuler")
      (i "checkedLocalLabels") (i "checkedUniqueLabels")),
    ("checkedRawRenditionMap", fun i => checkedRawRenditionMap (i "checkedFlagInvolution")
      (i "checkedRenditionMap")),
    ("checkedMapInBlock", fun i => checkedMapInBlock (i "fill") (i "checkedRawRenditionMap")),
    ("checkedFacePeriod", fun _ => checkedFacePeriod),
    ("consumeFaceLabel", fun _ => consumeFaceLabel),
    ("matchFaceLabels", fun i => matchFaceLabels (i "consumeFaceLabel")),
    ("checkedAppearsAround", fun i => checkedAppearsAround (i "checkedFlagOrbit")
      (i "checkedFacePeriod") (i "matchFaceLabels")),
    ("writePortCodes", fun _ => writePortCodes),
    ("checkedOuterFace", fun i => checkedOuterFace (i "writePortCodes")
      (i "checkedAppearsAround")),
    ("checkedFaceAbsent", fun i => checkedFaceAbsent (i "checkedFlagOrbit")),
    ("checkedDistinctFaces", fun i => checkedDistinctFaces (i "checkedFaceAbsent"))]⟩

private def smallRendMod : Module String :=
  ⟨[("checkedCellEnd", fun i => checkedCellEnd (i "checkedListEnd")),
    ("checkedCellsEnd", fun i => checkedCellsEnd (i "checkedCellEnd")),
    ("checkedRenditionTail", fun i => checkedRenditionTail (i "checkedCellsEnd")),
    ("checkedRenditionLayout", fun i => checkedRenditionLayout (i "checkedNodeMapEnd")
      (i "checkedRenditionTail")),
    ("checkedCellEdge", fun i => checkedCellEdge (i "find")),
    ("checkedCellEdges", fun i => checkedCellEdges (i "checkedCellEdge")),
    ("checkedListSubset", fun i => checkedListSubset (i "find")),
    ("checkedAllBelow", fun _ => checkedAllBelow),
    ("checkedRenditionCell", fun i => checkedRenditionCell (i "checkedVertices")
      (i "checkedListSubset") (i "checkedAllBelow") (i "checkedCellEdges")
      (i "writePortCodes") (i "checkedAppearsAround")),
    ("writeMaskedEdge", fun i => writeMaskedEdge (i "find")),
    ("buildMaskedEdges", fun i => buildMaskedEdges (i "writeMaskedEdge")),
    ("writeDepthContext", fun _ => writeDepthContext),
    ("checkDepthCandidate", fun i => checkDepthCandidate (i "fill") (i "checkedTaggedCrooked")),
    ("scanDepthCand", fun i => scanDepthCandidates (i "checkDepthCandidate")
      (i "advanceDigitArray")),
    ("scanDepthLengths", fun i => scanDepthLengths (i "fill") (i "scanDepthCand")),
    ("checkedCellDepth", fun i => checkedCellDepth (i "fill") (i "buildMaskedEdges")
      (i "writeDepthContext") (i "scanDepthLengths")),
    ("checkedIsNode", fun i => checkedIsNode (i "find")),
    ("checkedCellNodePorts", fun i => checkedCellNodePorts (i "checkedIsNode") (i "find")),
    ("checkedPackedCell", fun i => checkedPackedCell (i "checkedRenditionCell")
      (i "checkedCellDepth") (i "checkedCellNodePorts")),
    ("nonCenterCell", fun _ => nonCenterCell),
    ("checkedPackedCells", fun i => checkedPackedCells (i "nonCenterCell")
      (i "checkedPackedCell") (i "checkedCellEnd")),
    ("checkedRenditionCellsAndFaces", fun i => checkedRenditionCellsAndFaces
      (i "checkedPackedCells") (i "checkedDistinctFaces")),
    ("checkedCellMember", fun i => checkedCellMember (i "find")),
    ("countCellOwners", fun i => countCellOwners (i "checkedCellMember") (i "checkedCellEnd")),
    ("checkedRenditionOwner", fun i => checkedRenditionOwner (i "checkedIsNode")
      (i "countCellOwners")),
    ("checkedRenditionOwners", fun i => checkedRenditionOwners (i "checkedRenditionOwner")),
    ("checkedDecodedRendition", fun i => checkedDecodedRendition (i "checkedOuterFace")
      (i "checkedRenditionCellsAndFaces") (i "checkedRenditionOwners")),
    ("checkedRenditionArrays", fun i => checkedRenditionArrays (i "checkedMapInBlock")
      (i "checkedDecodedRendition")),
    ("checkedTaggedRendition", fun i => checkedTaggedRendition (i "checkedRenditionLayout")
      (i "checkedRenditionArrays"))]⟩

private def smallSearchMod : Module String :=
  ⟨[("advanceDigitArray", fun _ => advanceDigitArray),
    ("smallSocietyCheck", fun i => smallSocietyCheck (i "checkedTaggedRendition")
      (i "checkedTaggedCrooked") (i "fill")),
    ("checkSmallCandidate", fun i => checkSmallCandidate (i "smallSocietyCheck")),
    ("scanOuterCand", fun i => scanDepthCandidates (i "checkSmallCandidate")
      (i "advanceDigitArray")),
    ("scanFirstAnswer", fun i => scanFirstAnswer (i "fill") (i "scanOuterCand")),
    ("writeSmallSearchContext", fun _ => writeSmallSearchContext),
    ("smallSearchEnd", fun _ => smallSearchEnd),
    ("smallSocietySearch", fun i => smallSocietySearch (i "writeSmallSearchContext")
      (i "scanFirstAnswer") (i "smallSearchEnd"))]⟩

private def smallSocietyMods : List (Module String) :=
  [smallStdMod, smallTxMod, smallMapMod, smallRendMod, smallSearchMod]

/-- The single deterministic module implementing exhaustive search for small societies. -/
def smallSocietyMod : Module String :=
  ⟨linkProcs smallSocietyMods⟩

private theorem smallStdMod_noRand : smallStdMod.NoRand := by
  unfold smallStdMod; wram_no_rand

private theorem smallTxMod_noRand : smallTxMod.NoRand := by
  unfold smallTxMod; wram_no_rand

private theorem smallMapMod_noRand : smallMapMod.NoRand := by
  unfold smallMapMod; wram_no_rand

private theorem smallRendMod_noRand : smallRendMod.NoRand := by
  unfold smallRendMod; wram_no_rand

private theorem smallSearchMod_noRand : smallSearchMod.NoRand := by
  unfold smallSearchMod; wram_no_rand

private theorem smallSocietyMod_noRand : smallSocietyMod.NoRand := by
  intro q hq idx
  simp only [smallSocietyMod, smallSocietyMods, linkProcs, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with ⟨m, rfl | rfl | rfl | rfl | rfl, hm⟩
  · exact smallStdMod_noRand q hm idx
  · exact smallTxMod_noRand q hm idx
  · exact smallMapMod_noRand q hm idx
  · exact smallRendMod_noRand q hm idx
  · exact smallSearchMod_noRand q hm idx

private theorem smallSocietyMod_names_nodup : smallSocietyMod.names.Nodup := by
  fast_names_nodup

private theorem smallSocietyMod_entry_mem : "smallSocietySearch" ∈ smallSocietyMod.names := by
  fast_names_mem

private theorem placed_sub {m : Module String} {p : Program} {idx : String → ℕ}
    (hp : smallSocietyMod.Placed p idx) (hm : m ∈ smallSocietyMods) :
    m.Placed p idx :=
  fun n b hq => hp n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private theorem smallSocietySpec_vacuous {w d : ℕ} {T : ℕ → ℕ → ℕ} {p : Program} {f : ℕ}
    {body : Stmt} (hp : p.procs[f]? = some body) (hw : ¬ 1 < 2 ^ w) :
    Meets w p f (smallSocietySpec w d T) := by
  sep_enter ⟨q, S, r⟩ with hq hS ha hh
  have hge : 2 ≤ smallSocietySpace d q S.size := by
    unfold smallSocietySpace
    calc 2 ≤ q + S.size + 2 := by wr_omega
      _ = (q + S.size + 2) ^ 1 := (pow_one _).symm
      _ ≤ (q + S.size + 2) ^ (d + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  wr_omega

private theorem smallTx_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hStd : smallStdMod.Placed p idx) (hTx : smallTxMod.Placed p idx)
    (hInc : Meets w p (idx "advanceDigitArray") (advanceDigitArraySpec w)) :
    Meets w p (idx "checkedListEnd") (checkedListEndSpec w) ∧
    Meets w p (idx "checkedVertices") (checkedVerticesSpec w) ∧
    Meets w p (idx "checkedTaggedCrooked") (checkedTaggedCrookedSpec w) := by
  have hFind : p.procs[idx "find"]? = some WordRAM.Std.find := get_proc hStd "find"
  have hListP : p.procs[idx "checkedListEnd"]? = some checkedListEnd := get_proc hTx "checkedListEnd"
  have hPathEnd := checkedPathEnd_meets hw (get_proc hTx "checkedPathEnd") hListP
  have hVerts := checkedVertices_meets hw (get_proc hTx "checkedVertices") hFind
  have hSegMem := checkedSegmentMember_meets (w := w) (get_proc hTx "checkedSegmentMember")
  have hDecCrooked := checkedDecodedCrooked_meets (get_proc hTx "checkedDecodedCrooked")
    (checkedProperPathList_meets (get_proc hTx "checkedProperPathList") hPathEnd
      (checkedEncodedPath_meets (get_proc hTx "checkedEncodedPath")
        (checkedGraphPath_meets (get_proc hTx "checkedGraphPath") hVerts
          (checkedPathEdges_meets hw (get_proc hTx "checkedPathEdges") (get_proc hTx "checkedEdgeJoins")))
        (checkedPathInterior_meets (w := w) (get_proc hTx "checkedPathInterior") hFind)))
    (collectPathArrays_meets (get_proc hTx "collectPathArrays") hPathEnd
      (copyPathVerticesEnds_meets (w := w) (get_proc hTx "copyPathVerticesEnds") (get_proc hStd "copy")))
    hVerts
    (checkedHasSegments_meets (get_proc hTx "checkedHasSegments")
      (scanDepthCandidates_meets (get_proc hTx "scanSegCand")
        (checkedSegmentWitness_meets (get_proc hTx "checkedSegmentWitness")
          (checkedSegmentPair_meets (get_proc hTx "checkedSegmentPair")
            (checkedSegmentsDisjoint_meets (get_proc hTx "checkedSegmentsDisjoint") hSegMem)
            (checkedEveryOpposite_meets (get_proc hTx "checkedEveryOpposite")
              (checkedOppositeSegments_meets (get_proc hTx "checkedOppositeSegments") hSegMem))))
        hInc))
    (writeEndPositions_meets (w := w) (get_proc hTx "writeEndPositions") hFind)
    (checkedCrookedEnds_meets (get_proc hTx "checkedCrookedEnds")
      (checkedEndsSeparated_meets (get_proc hTx "checkedEndsSeparated")
        (checkedArcHasEnd_meets (get_proc hTx "checkedArcHasEnd")
          (checkedCyclicBetween_meets (w := w) (get_proc hTx "checkedCyclicBetween")))))
  exact ⟨checkedListEnd_meets hw hListP, hVerts,
    checkedTaggedCrooked_meets (get_proc hTx "checkedTaggedCrooked")
      (checkedTransactionLayout_meets (get_proc hTx "checkedTransactionLayout")
        (checkedPathsEnd_meets hw (get_proc hTx "checkedPathsEnd") hPathEnd)) hDecCrooked⟩

private theorem smallMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hStd : smallStdMod.Placed p idx) (hMap : smallMapMod.Placed p idx) :
    Meets w p (idx "checkedNodeMapEnd") (checkedNodeMapEndSpec w) ∧
    Meets w p (idx "checkedMapInBlock") (checkedMapInBlockSpec w) ∧
    Meets w p (idx "writePortCodes") (writePortCodesSpec w) ∧
    Meets w p (idx "checkedAppearsAround") (checkedAppearsAroundSpec w) ∧
    Meets w p (idx "checkedOuterFace") (checkedOuterFaceSpec w) ∧
    Meets w p (idx "checkedDistinctFaces") (checkedDistinctFacesSpec w) := by
  have hInv := checkedFlagInvolution_meets (w := w) (get_proc hMap "checkedFlagInvolution")
  have hOrbit := checkedFlagOrbit_meets (w := w) (get_proc hMap "checkedFlagOrbit")
  have hMapBlock := checkedMapInBlock_meets (get_proc hMap "checkedMapInBlock") (get_proc hStd "fill")
    (checkedRawRenditionMap_meets (get_proc hMap "checkedRawRenditionMap") hInv
      (checkedRenditionMap_meets (get_proc hMap "checkedRenditionMap") hInv
        (checkedFlagPair_meets (w := w) (get_proc hMap "checkedFlagPair"))
        (checkedFlagConnectivity_meets (get_proc hMap "checkedFlagConnectivity")
          (buildFlagAdjacency_meets (w := w) (get_proc hMap "buildFlagAdjacency"))
          (WordRAM.Std.bfs_meets (w := w) (get_proc hStd "bfs")
            (WordRAM.Std.bfsScan_meets (w := w) (get_proc hStd "bfsScan")))
          (checkedFlagDistances_meets (w := w) (get_proc hMap "checkedFlagDistances") (get_proc hStd "find")))
        (checkedSphereEuler_meets (get_proc hMap "checkedSphereEuler")
          (checkedFlagOrbitCount_meets (get_proc hMap "checkedFlagOrbitCount")
            (checkedLeastOrbitFlag_meets (get_proc hMap "checkedLeastOrbitFlag") hOrbit)))
        (checkedLocalLabels_meets (w := w) (get_proc hMap "checkedLocalLabels"))
        (checkedUniqueLabels_meets (get_proc hMap "checkedUniqueLabels")
          (checkedLabelRow_meets (get_proc hMap "checkedLabelRow")
            (checkedLabelPair_meets (get_proc hMap "checkedLabelPair") hOrbit)))))
  have hAround := checkedAppearsAround_meets (get_proc hMap "checkedAppearsAround") hOrbit
    (checkedFacePeriod_meets (w := w) (get_proc hMap "checkedFacePeriod"))
    (matchFaceLabels_meets (get_proc hMap "matchFaceLabels")
      (consumeFaceLabel_meets (w := w) (get_proc hMap "consumeFaceLabel")))
  have hPorts := writePortCodes_meets (w := w) (get_proc hMap "writePortCodes")
  exact ⟨checkedNodeMapEnd_meets (w := w) (get_proc hMap "checkedNodeMapEnd"), hMapBlock,
    hPorts, hAround, checkedOuterFace_meets (get_proc hMap "checkedOuterFace") hPorts hAround,
    checkedDistinctFaces_meets (get_proc hMap "checkedDistinctFaces")
      (checkedFaceAbsent_meets (get_proc hMap "checkedFaceAbsent") hOrbit)⟩

private theorem smallRend_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hStd : smallStdMod.Placed p idx) (hRend : smallRendMod.Placed p idx)
    (hList : Meets w p (idx "checkedListEnd") (checkedListEndSpec w))
    (hVerts : Meets w p (idx "checkedVertices") (checkedVerticesSpec w))
    (hTagCrooked : Meets w p (idx "checkedTaggedCrooked") (checkedTaggedCrookedSpec w))
    (hInc : Meets w p (idx "advanceDigitArray") (advanceDigitArraySpec w))
    (hMapEnd : Meets w p (idx "checkedNodeMapEnd") (checkedNodeMapEndSpec w))
    (hMapBlock : Meets w p (idx "checkedMapInBlock") (checkedMapInBlockSpec w))
    (hPorts : Meets w p (idx "writePortCodes") (writePortCodesSpec w))
    (hAround : Meets w p (idx "checkedAppearsAround") (checkedAppearsAroundSpec w))
    (hOuter : Meets w p (idx "checkedOuterFace") (checkedOuterFaceSpec w))
    (hDistinct : Meets w p (idx "checkedDistinctFaces") (checkedDistinctFacesSpec w)) :
    Meets w p (idx "checkedTaggedRendition") (checkedTaggedRenditionSpec w) := by
  have hFind : p.procs[idx "find"]? = some WordRAM.Std.find := get_proc hStd "find"
  have hFill : p.procs[idx "fill"]? = some WordRAM.Std.fill := get_proc hStd "fill"
  have hCellEnd := checkedCellEnd_meets (get_proc hRend "checkedCellEnd") hList
  have hIsNode := checkedIsNode_meets (w := w) (get_proc hRend "checkedIsNode") hFind
  have hPackedCell := checkedPackedCell_meets (get_proc hRend "checkedPackedCell")
    (checkedRenditionCell_meets (get_proc hRend "checkedRenditionCell") hVerts
      (checkedListSubset_meets (w := w) (get_proc hRend "checkedListSubset") hFind)
      (checkedAllBelow_meets (w := w) (get_proc hRend "checkedAllBelow"))
      (checkedCellEdges_meets (get_proc hRend "checkedCellEdges")
        (checkedCellEdge_meets (w := w) (get_proc hRend "checkedCellEdge") hFind))
      hPorts hAround)
    (checkedCellDepth_meets (get_proc hRend "checkedCellDepth") hFill
      (buildMaskedEdges_meets (get_proc hRend "buildMaskedEdges")
        (writeMaskedEdge_meets (w := w) (get_proc hRend "writeMaskedEdge") hFind))
      (writeDepthContext_meets (w := w) (get_proc hRend "writeDepthContext"))
      (vortexWordScan_meets (get_proc hRend "scanDepthLengths")
        (get_proc hRend "scanDepthCand") (get_proc hRend "checkDepthCandidate")
        hFill hInc hTagCrooked))
    (checkedCellNodePorts_meets (get_proc hRend "checkedCellNodePorts") hIsNode hFind)
  have hDecoded := checkedDecodedRendition_meets (get_proc hRend "checkedDecodedRendition") hOuter
    (checkedRenditionCellsAndFaces_meets (get_proc hRend "checkedRenditionCellsAndFaces")
      (checkedPackedCells_meets (get_proc hRend "checkedPackedCells")
        (nonCenterCell_meets hw (get_proc hRend "nonCenterCell")) hPackedCell hCellEnd) hDistinct)
    (checkedRenditionOwners_meets (get_proc hRend "checkedRenditionOwners")
      (checkedRenditionOwner_meets (get_proc hRend "checkedRenditionOwner") hIsNode
        (countCellOwners_meets (get_proc hRend "countCellOwners")
          (checkedCellMember_meets (w := w) (get_proc hRend "checkedCellMember") hFind) hCellEnd)))
  exact checkedTaggedRendition_meets (get_proc hRend "checkedTaggedRendition")
    (checkedRenditionLayout_meets (get_proc hRend "checkedRenditionLayout") hMapEnd
      (checkedRenditionTail_meets (get_proc hRend "checkedRenditionTail")
        (checkedCellsEnd_meets hw (get_proc hRend "checkedCellsEnd") hCellEnd)))
    (checkedRenditionArrays_meets (get_proc hRend "checkedRenditionArrays") hMapBlock hDecoded)

private theorem smallSocietyMod_meets (hCP : CrookedPathsContract) (hC : CylinderContract)
    {w : ℕ} {p : Program} {idx : String → ℕ} (hp : smallSocietyMod.Placed p idx) :
    Meets w p (idx "smallSocietySearch")
      (smallSocietySpec w smallSocietySearchDegree smallSocietySearchTime) := by
  have hStd := placed_sub (m := smallStdMod) hp (by unfold smallSocietyMods; wram_module_mem)
  have hTx := placed_sub (m := smallTxMod) hp (by unfold smallSocietyMods; wram_module_mem)
  have hMap := placed_sub (m := smallMapMod) hp (by unfold smallSocietyMods; wram_module_mem)
  have hRend := placed_sub (m := smallRendMod) hp (by unfold smallSocietyMods; wram_module_mem)
  have hSearch := placed_sub (m := smallSearchMod) hp (by unfold smallSocietyMods; wram_module_mem)
  have hEntryP : p.procs[idx "smallSocietySearch"]? = some (smallSocietySearch
      (idx "writeSmallSearchContext") (idx "scanFirstAnswer") (idx "smallSearchEnd")) :=
    get_proc hSearch "smallSocietySearch"
  by_cases hw : 1 < 2 ^ w
  · have hFill : p.procs[idx "fill"]? = some WordRAM.Std.fill := get_proc hStd "fill"
    have hInc := advanceDigitArray_meets (w := w) (get_proc hSearch "advanceDigitArray")
    obtain ⟨hList, hVerts, hTagCrooked⟩ := smallTx_meets hw hStd hTx hInc
    obtain ⟨hMapEnd, hMapBlock, hPorts, hAround, hOuter, hDistinct⟩ := smallMap_meets hStd hMap
    have hTagRend := smallRend_meets hw hStd hRend hList hVerts hTagCrooked hInc
      hMapEnd hMapBlock hPorts hAround hOuter hDistinct
    have hScanFirst := scanFirstAnswer_meets (get_proc hSearch "scanFirstAnswer") hFill
      (scanFirstCandidate_meets (get_proc hSearch "scanOuterCand")
        (checkSmallCandidate_meets (get_proc hSearch "checkSmallCandidate")
          (smallSocietyCheck_meets (get_proc hSearch "smallSocietyCheck") hTagRend hTagCrooked hFill)) hInc)
    refine smallSocietySearch_meets hEntryP
      (writeSmallSearchContext_meets (w := w) (get_proc hSearch "writeSmallSearchContext"))
      hScanFirst (smallSearchEnd_meets (w := w) (get_proc hSearch "smallSearchEnd")) ?_
    intro q S hq hS
    obtain ⟨out, hout⟩ := exists_societyAnswer_of_contracts hCP hC hq hS
    exact exists_bounded_societyAnswer hS hout
  · exact smallSocietySpec_vacuous hEntryP hw

/-- Topological call order of the 95 procedures in `smallSocietyMod`, starting with the entry
`"smallSocietySearch"`. Every procedure calls only procedures strictly later in this list. -/
private def smallSocietyCallOrder : List String :=
  ["smallSocietySearch", "writeSmallSearchContext", "scanFirstAnswer", "smallSearchEnd",
   "scanOuterCand", "checkSmallCandidate", "smallSocietyCheck", "checkedTaggedRendition",
   "checkedRenditionLayout", "checkedRenditionArrays", "checkedNodeMapEnd",
   "checkedRenditionTail", "checkedMapInBlock", "checkedDecodedRendition", "checkedCellsEnd",
   "checkedRawRenditionMap", "checkedOuterFace", "checkedRenditionCellsAndFaces",
   "checkedRenditionOwners", "checkedRenditionMap", "checkedFlagInvolution",
   "checkedPackedCells", "checkedDistinctFaces", "checkedRenditionOwner", "checkedFlagPair",
   "checkedSphereEuler", "checkedLocalLabels", "checkedUniqueLabels",
   "checkedFlagConnectivity", "nonCenterCell", "checkedPackedCell", "checkedFaceAbsent",
   "countCellOwners", "checkedCellEnd", "checkedFlagOrbitCount", "checkedLabelRow",
   "buildFlagAdjacency", "bfs", "checkedFlagDistances", "checkedRenditionCell",
   "writePortCodes", "checkedAppearsAround", "checkedFacePeriod", "matchFaceLabels",
   "consumeFaceLabel", "checkedCellDepth", "checkedCellNodePorts", "checkedIsNode",
   "checkedCellMember", "checkedLeastOrbitFlag", "checkedLabelPair", "checkedFlagOrbit",
   "bfsScan", "checkedListSubset", "checkedAllBelow", "checkedCellEdges", "writeDepthContext",
   "buildMaskedEdges", "scanDepthLengths", "checkedCellEdge", "writeMaskedEdge",
   "scanDepthCand", "checkDepthCandidate", "fill", "checkedTaggedCrooked",
   "checkedTransactionLayout", "checkedDecodedCrooked", "checkedPathsEnd",
   "checkedProperPathList", "collectPathArrays", "checkedHasSegments", "writeEndPositions",
   "checkedCrookedEnds", "checkedPathEnd", "checkedEncodedPath", "copyPathVerticesEnds",
   "scanSegCand", "advanceDigitArray", "checkedEndsSeparated", "checkedListEnd",
   "checkedGraphPath", "checkedVertices", "checkedPathInterior", "find", "copy",
   "checkedSegmentWitness", "checkedArcHasEnd", "checkedPathEdges", "checkedSegmentPair",
   "checkedCyclicBetween", "checkedEdgeJoins", "checkedSegmentsDisjoint",
   "checkedEveryOpposite", "checkedOppositeSegments", "checkedSegmentMember"]

private theorem smallSocietyCallOrder_nodup_and_mem :
    smallSocietyCallOrder.Nodup ∧ ∀ n ∈ smallSocietyCallOrder, n ∈ smallSocietyMod.names := by
  fast_names_perm_nodup_subset smallSocietyMod_names_nodup

private theorem smallSocietyCallOrder_nodup : smallSocietyCallOrder.Nodup :=
  smallSocietyCallOrder_nodup_and_mem.1

local macro "cf_step " x:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    intro _idx _j _hj
    simp only [$x, Stmt.Calls, Wram.calls_forUp, Wram.calls_forRange,
      false_or, or_false, or_self] at _hj
    repeat (first
      | exact False.elim _hj
      | fast_names_calls_forward smallSocietyCallOrder_nodup _hj
      | rcases _hj with _hj | _hj)))

private theorem smallStdMod_callsForward :
    ∀ p ∈ smallStdMod.procs, ∀ (idx : String → ℕ) j, (p.2 idx).Calls j →
      ∃ n' ∈ smallSocietyCallOrder,
        smallSocietyCallOrder.idxOf p.1 < smallSocietyCallOrder.idxOf n' ∧ j = idx n' := by
  intro p hp
  simp only [smallStdMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · cf_step WordRAM.Std.find
  · cf_step WordRAM.Std.fill
  · cf_step WordRAM.Std.copy
  · cf_step WordRAM.Std.bfsScan
  · cf_step WordRAM.Std.bfs

private theorem smallTxMod_callsForward :
    ∀ p ∈ smallTxMod.procs, ∀ (idx : String → ℕ) j, (p.2 idx).Calls j →
      ∃ n' ∈ smallSocietyCallOrder,
        smallSocietyCallOrder.idxOf p.1 < smallSocietyCallOrder.idxOf n' ∧ j = idx n' := by
  intro p hp
  simp only [smallTxMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cf_step checkedListEnd
  · cf_step checkedPathEnd
  · cf_step checkedPathsEnd
  · cf_step checkedTransactionLayout
  · cf_step checkedEdgeJoins
  · cf_step checkedPathEdges
  · cf_step checkedVertices
  · cf_step checkedGraphPath
  · cf_step checkedPathInterior
  · cf_step checkedEncodedPath
  · cf_step checkedProperPathList
  · cf_step copyPathVerticesEnds
  · cf_step collectPathArrays
  · cf_step checkedSegmentMember
  · cf_step checkedSegmentsDisjoint
  · cf_step checkedOppositeSegments
  · cf_step checkedEveryOpposite
  · cf_step checkedSegmentPair
  · cf_step checkedSegmentWitness
  · cf_step scanDepthCandidates
  · cf_step checkedHasSegments
  · cf_step writeEndPositions
  · cf_step checkedCyclicBetween
  · cf_step checkedArcHasEnd
  · cf_step checkedEndsSeparated
  · cf_step checkedCrookedEnds
  · cf_step checkedDecodedCrooked
  · cf_step checkedTaggedCrooked

private theorem smallMapMod_callsForward :
    ∀ p ∈ smallMapMod.procs, ∀ (idx : String → ℕ) j, (p.2 idx).Calls j →
      ∃ n' ∈ smallSocietyCallOrder,
        smallSocietyCallOrder.idxOf p.1 < smallSocietyCallOrder.idxOf n' ∧ j = idx n' := by
  intro p hp
  simp only [smallMapMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · cf_step checkedNodeMapEnd
  · cf_step checkedFlagInvolution
  · cf_step checkedFlagPair
  · cf_step checkedFlagOrbit
  · cf_step checkedLeastOrbitFlag
  · cf_step checkedFlagOrbitCount
  · cf_step checkedSphereEuler
  · cf_step buildFlagAdjacency
  · cf_step checkedFlagDistances
  · cf_step checkedFlagConnectivity
  · cf_step checkedLocalLabels
  · cf_step checkedLabelPair
  · cf_step checkedLabelRow
  · cf_step checkedUniqueLabels
  · cf_step checkedRenditionMap
  · cf_step checkedRawRenditionMap
  · cf_step checkedMapInBlock
  · cf_step checkedFacePeriod
  · cf_step consumeFaceLabel
  · cf_step matchFaceLabels
  · cf_step checkedAppearsAround
  · cf_step writePortCodes
  · cf_step checkedOuterFace
  · cf_step checkedFaceAbsent
  · cf_step checkedDistinctFaces

private theorem smallRendMod_callsForward :
    ∀ p ∈ smallRendMod.procs, ∀ (idx : String → ℕ) j, (p.2 idx).Calls j →
      ∃ n' ∈ smallSocietyCallOrder,
        smallSocietyCallOrder.idxOf p.1 < smallSocietyCallOrder.idxOf n' ∧ j = idx n' := by
  intro p hp
  simp only [smallRendMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cf_step checkedCellEnd
  · cf_step checkedCellsEnd
  · cf_step checkedRenditionTail
  · cf_step checkedRenditionLayout
  · cf_step checkedCellEdge
  · cf_step checkedCellEdges
  · cf_step checkedListSubset
  · cf_step checkedAllBelow
  · cf_step checkedRenditionCell
  · cf_step writeMaskedEdge
  · cf_step buildMaskedEdges
  · cf_step writeDepthContext
  · cf_step checkDepthCandidate
  · cf_step scanDepthCandidates
  · cf_step scanDepthLengths
  · cf_step checkedCellDepth
  · cf_step checkedIsNode
  · cf_step checkedCellNodePorts
  · cf_step checkedPackedCell
  · cf_step nonCenterCell
  · cf_step checkedPackedCells
  · cf_step checkedRenditionCellsAndFaces
  · cf_step checkedCellMember
  · cf_step countCellOwners
  · cf_step checkedRenditionOwner
  · cf_step checkedRenditionOwners
  · cf_step checkedDecodedRendition
  · cf_step checkedRenditionArrays
  · cf_step checkedTaggedRendition

private theorem smallSearchMod_callsForward :
    ∀ p ∈ smallSearchMod.procs, ∀ (idx : String → ℕ) j, (p.2 idx).Calls j →
      ∃ n' ∈ smallSocietyCallOrder,
        smallSocietyCallOrder.idxOf p.1 < smallSocietyCallOrder.idxOf n' ∧ j = idx n' := by
  intro p hp
  simp only [smallSearchMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cf_step advanceDigitArray
  · cf_step smallSocietyCheck
  · cf_step checkSmallCandidate
  · cf_step scanDepthCandidates
  · cf_step scanFirstAnswer
  · cf_step writeSmallSearchContext
  · cf_step smallSearchEnd
  · cf_step smallSocietySearch

private theorem smallSocietyMod_callsForward :
    Wram.CallsForward [smallSocietyMod] smallSocietyCallOrder := by
  have hall : ∀ p ∈ smallSocietyMod.procs, ∀ (idx : String → ℕ) j, (p.2 idx).Calls j →
      ∃ n' ∈ smallSocietyCallOrder,
        smallSocietyCallOrder.idxOf p.1 < smallSocietyCallOrder.idxOf n' ∧ j = idx n' := by
    intro p hp
    simp only [smallSocietyMod, smallSocietyMods, linkProcs, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨m, rfl | rfl | rfl | rfl | rfl, hm⟩
    · exact smallStdMod_callsForward p hm
    · exact smallTxMod_callsForward p hm
    · exact smallMapMod_callsForward p hm
    · exact smallRendMod_callsForward p hm
    · exact smallSearchMod_callsForward p hm
  intro n hn
  have h1 : n ∈ smallSocietyMod.names := smallSocietyCallOrder_nodup_and_mem.2 n hn
  obtain ⟨⟨n', b⟩, hpb, rfl⟩ := List.mem_map.mp h1
  exact ⟨smallSocietyMod, List.mem_cons_self, b, hpb, hall (n', b) hpb⟩

private theorem smallSocietyMod_depthOk :
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ) (ω : ℕ → Bool) (r : ℕ)
      (args : List Expr) (st : State), smallSocietyMod.Placed p idx →
        Wram.DepthOk w p ω smallSocietyCallOrder.length
          (.call r (idx "smallSocietySearch") args) st := by
  intro w p idx ω r args st hp
  have hpl : ∀ m ∈ [smallSocietyMod], m.Placed p idx := by simpa using hp
  exact smallSocietyMod_callsForward.depthOk hpl "smallSocietySearch" (by fast_names_mem) r args st

/-- `SmallSocietyContract` follows from `CrookedPathsContract` and `CylinderContract`:
the bounded exhaustive-search module `smallSocietyMod` runs in fixed polynomial space
`(q + N + 2) ^ (smallSocietySearchDegree + 1)` and computable time `smallSocietySearchTime q N`,
finds an encoded answer because the two contracts guarantee existence of an answer and
`exists_bounded_societyAnswer` bounds its encoding length and word values by `200 * (N + 2)`,
and its call graph is acyclic of depth at most `95`. -/
theorem smallSocietyContract_of_contracts
    (hCP : CrookedPathsContract) (hC : CylinderContract) :
    SmallSocietyContract :=
  ⟨smallSocietySearchDegree, smallSocietySearchTime, smallSocietySearchTime_computable,
    smallSocietyMod, "smallSocietySearch", smallSocietyMod_noRand, smallSocietyMod_names_nodup,
    smallSocietyMod_entry_mem, fun _ _ _ hp => smallSocietyMod_meets hCP hC hp,
    smallSocietyCallOrder.length, smallSocietyMod_depthOk⟩

end MinorDecomp
