module

public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Drivers.SmallSocietyCandidate
import MinorDecomp.Drivers.SmallSocietyCellDepth
import MinorDecomp.Drivers.SmallSocietyCellList
import MinorDecomp.Drivers.SmallSocietyCellLocal
import MinorDecomp.Drivers.SmallSocietyCellMember
import MinorDecomp.Drivers.SmallSocietyCells
import MinorDecomp.Drivers.SmallSocietyCellsAndFaces
import MinorDecomp.Drivers.SmallSocietyCheck
import MinorDecomp.Drivers.SmallSocietyChecker
import MinorDecomp.Drivers.SmallSocietyCrooked
import MinorDecomp.Drivers.SmallSocietyDecodeMap
import MinorDecomp.Drivers.SmallSocietyDecodedRendition
import MinorDecomp.Drivers.SmallSocietyDepthContext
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
import MinorDecomp.Drivers.SmallSocietyMapWorkspace
import MinorDecomp.Drivers.SmallSocietyMask
import MinorDecomp.Drivers.SmallSocietyNodeMembership
import MinorDecomp.Drivers.SmallSocietyOrbits
import MinorDecomp.Drivers.SmallSocietyOuterFace
import MinorDecomp.Drivers.SmallSocietyOwnershipCount
import MinorDecomp.Drivers.SmallSocietyOwnershipScan
import MinorDecomp.Drivers.SmallSocietyPackedCell
import MinorDecomp.Drivers.SmallSocietyPackedCells
import MinorDecomp.Drivers.SmallSocietyPathArrays
import MinorDecomp.Drivers.SmallSocietyPathList
import MinorDecomp.Drivers.SmallSocietyPortCodes
import MinorDecomp.Drivers.SmallSocietyProperList
import MinorDecomp.Drivers.SmallSocietyRenditionArrays
import MinorDecomp.Drivers.SmallSocietyRenditionBound
import MinorDecomp.Drivers.SmallSocietyRenditionLayout
import MinorDecomp.Drivers.SmallSocietyRenditionTail
import MinorDecomp.Drivers.SmallSocietySearch
import MinorDecomp.Drivers.SmallSocietySearchTime
import MinorDecomp.Drivers.SmallSocietySegments
import MinorDecomp.Drivers.SmallSocietyTaggedRendition
import MinorDecomp.Drivers.SmallSocietyTaggedTransaction
import MinorDecomp.Drivers.SmallSocietyTransactionCheck
import MinorDecomp.Drivers.SmallSocietyTransactionSegments
import WordRAM.Sep.Tactic
import WordRAM.Std.Array
import WordRAM.Std.Bfs
import WordRAM.Std.Search

/-!
# The `SmallSociety` module and contract

Links the exhaustive-search procedure `smallSocietySearch`, the answer checker, and all
sub-procedures into a single deterministic `Module String`, and proves `SmallSocietyContract`
from `CrookedPathsContract` and `CylinderContract`.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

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

private theorem smallSocietyMod_names_nodup : smallSocietyMod.names.Nodup :=
  nodup_of_check (by decide)

private theorem smallSocietyMod_entry_mem : "smallSocietySearch" ∈ smallSocietyMod.names := by
  decide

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
  have hFind : p.procs[idx "find"]? = some WordRAM.Std.find :=
    hStd.get (n := "find") (by unfold smallStdMod; wram_module_mem)
  have hCopy : p.procs[idx "copy"]? = some WordRAM.Std.copy :=
    hStd.get (n := "copy") (by unfold smallStdMod; wram_module_mem)
  have hListP : p.procs[idx "checkedListEnd"]? = some checkedListEnd :=
    hTx.get (n := "checkedListEnd") (by unfold smallTxMod; wram_module_mem)
  have hList := checkedListEnd_meets hw hListP
  have hPathEnd := checkedPathEnd_meets hw
    (hTx.get (n := "checkedPathEnd") (by unfold smallTxMod; wram_module_mem)) hListP
  have hPathsEnd := checkedPathsEnd_meets hw
    (hTx.get (n := "checkedPathsEnd") (by unfold smallTxMod; wram_module_mem)) hPathEnd
  have hTxLayout := checkedTransactionLayout_meets
    (hTx.get (n := "checkedTransactionLayout") (by unfold smallTxMod; wram_module_mem)) hPathsEnd
  have hEdgeJoinsP : p.procs[idx "checkedEdgeJoins"]? = some checkedEdgeJoins :=
    hTx.get (n := "checkedEdgeJoins") (by unfold smallTxMod; wram_module_mem)
  have hPathEdges := checkedPathEdges_meets hw
    (hTx.get (n := "checkedPathEdges") (by unfold smallTxMod; wram_module_mem)) hEdgeJoinsP
  have hVerts := checkedVertices_meets hw
    (hTx.get (n := "checkedVertices") (by unfold smallTxMod; wram_module_mem)) hFind
  have hGraphPath := checkedGraphPath_meets
    (hTx.get (n := "checkedGraphPath") (by unfold smallTxMod; wram_module_mem)) hVerts hPathEdges
  have hPathInt := checkedPathInterior_meets (w := w)
    (hTx.get (n := "checkedPathInterior") (by unfold smallTxMod; wram_module_mem)) hFind
  have hEncPath := checkedEncodedPath_meets
    (hTx.get (n := "checkedEncodedPath") (by unfold smallTxMod; wram_module_mem)) hGraphPath hPathInt
  have hProper := checkedProperPathList_meets
    (hTx.get (n := "checkedProperPathList") (by unfold smallTxMod; wram_module_mem)) hPathEnd hEncPath
  have hCopyPath := copyPathVerticesEnds_meets (w := w)
    (hTx.get (n := "copyPathVerticesEnds") (by unfold smallTxMod; wram_module_mem)) hCopy
  have hCollect := collectPathArrays_meets
    (hTx.get (n := "collectPathArrays") (by unfold smallTxMod; wram_module_mem)) hPathEnd hCopyPath
  have hSegMem := checkedSegmentMember_meets (w := w)
    (hTx.get (n := "checkedSegmentMember") (by unfold smallTxMod; wram_module_mem))
  have hSegDisj := checkedSegmentsDisjoint_meets
    (hTx.get (n := "checkedSegmentsDisjoint") (by unfold smallTxMod; wram_module_mem)) hSegMem
  have hSegOpp := checkedOppositeSegments_meets
    (hTx.get (n := "checkedOppositeSegments") (by unfold smallTxMod; wram_module_mem)) hSegMem
  have hEveryOpp := checkedEveryOpposite_meets
    (hTx.get (n := "checkedEveryOpposite") (by unfold smallTxMod; wram_module_mem)) hSegOpp
  have hSegPair := checkedSegmentPair_meets
    (hTx.get (n := "checkedSegmentPair") (by unfold smallTxMod; wram_module_mem)) hSegDisj hEveryOpp
  have hSegWit := checkedSegmentWitness_meets
    (hTx.get (n := "checkedSegmentWitness") (by unfold smallTxMod; wram_module_mem)) hSegPair
  have hScanSeg := scanDepthCandidates_meets
    (hTx.get (n := "scanSegCand") (by unfold smallTxMod; wram_module_mem)) hSegWit hInc
  have hHasSeg := checkedHasSegments_meets
    (hTx.get (n := "checkedHasSegments") (by unfold smallTxMod; wram_module_mem)) hScanSeg
  have hEndPos := writeEndPositions_meets (w := w)
    (hTx.get (n := "writeEndPositions") (by unfold smallTxMod; wram_module_mem)) hFind
  have hCycBet := checkedCyclicBetween_meets (w := w)
    (hTx.get (n := "checkedCyclicBetween") (by unfold smallTxMod; wram_module_mem))
  have hArcEnd := checkedArcHasEnd_meets
    (hTx.get (n := "checkedArcHasEnd") (by unfold smallTxMod; wram_module_mem)) hCycBet
  have hEndSep := checkedEndsSeparated_meets
    (hTx.get (n := "checkedEndsSeparated") (by unfold smallTxMod; wram_module_mem)) hArcEnd
  have hCrooked := checkedCrookedEnds_meets
    (hTx.get (n := "checkedCrookedEnds") (by unfold smallTxMod; wram_module_mem)) hEndSep
  have hDecCrooked := checkedDecodedCrooked_meets
    (hTx.get (n := "checkedDecodedCrooked") (by unfold smallTxMod; wram_module_mem))
    hProper hCollect hVerts hHasSeg hEndPos hCrooked
  have hTagCrooked := checkedTaggedCrooked_meets
    (hTx.get (n := "checkedTaggedCrooked") (by unfold smallTxMod; wram_module_mem))
    hTxLayout hDecCrooked
  exact ⟨hList, hVerts, hTagCrooked⟩

private theorem smallMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hStd : smallStdMod.Placed p idx) (hMap : smallMapMod.Placed p idx) :
    Meets w p (idx "checkedNodeMapEnd") (checkedNodeMapEndSpec w) ∧
    Meets w p (idx "checkedMapInBlock") (checkedMapInBlockSpec w) ∧
    Meets w p (idx "writePortCodes") (writePortCodesSpec w) ∧
    Meets w p (idx "checkedAppearsAround") (checkedAppearsAroundSpec w) ∧
    Meets w p (idx "checkedOuterFace") (checkedOuterFaceSpec w) ∧
    Meets w p (idx "checkedDistinctFaces") (checkedDistinctFacesSpec w) := by
  have hFind : p.procs[idx "find"]? = some WordRAM.Std.find :=
    hStd.get (n := "find") (by unfold smallStdMod; wram_module_mem)
  have hFill : p.procs[idx "fill"]? = some WordRAM.Std.fill :=
    hStd.get (n := "fill") (by unfold smallStdMod; wram_module_mem)
  have hBfsScan := WordRAM.Std.bfsScan_meets (w := w)
    (hStd.get (n := "bfsScan") (by unfold smallStdMod; wram_module_mem))
  have hBfs := WordRAM.Std.bfs_meets (w := w)
    (hStd.get (n := "bfs") (by unfold smallStdMod; wram_module_mem)) hBfsScan
  have hMapEnd := checkedNodeMapEnd_meets (w := w)
    (hMap.get (n := "checkedNodeMapEnd") (by unfold smallMapMod; wram_module_mem))
  have hInv := checkedFlagInvolution_meets (w := w)
    (hMap.get (n := "checkedFlagInvolution") (by unfold smallMapMod; wram_module_mem))
  have hPair := checkedFlagPair_meets (w := w)
    (hMap.get (n := "checkedFlagPair") (by unfold smallMapMod; wram_module_mem))
  have hOrbit := checkedFlagOrbit_meets (w := w)
    (hMap.get (n := "checkedFlagOrbit") (by unfold smallMapMod; wram_module_mem))
  have hLeast := checkedLeastOrbitFlag_meets
    (hMap.get (n := "checkedLeastOrbitFlag") (by unfold smallMapMod; wram_module_mem)) hOrbit
  have hCount := checkedFlagOrbitCount_meets
    (hMap.get (n := "checkedFlagOrbitCount") (by unfold smallMapMod; wram_module_mem)) hLeast
  have hEuler := checkedSphereEuler_meets
    (hMap.get (n := "checkedSphereEuler") (by unfold smallMapMod; wram_module_mem)) hCount
  have hAdj := buildFlagAdjacency_meets (w := w)
    (hMap.get (n := "buildFlagAdjacency") (by unfold smallMapMod; wram_module_mem))
  have hDist := checkedFlagDistances_meets (w := w)
    (hMap.get (n := "checkedFlagDistances") (by unfold smallMapMod; wram_module_mem)) hFind
  have hConn := checkedFlagConnectivity_meets
    (hMap.get (n := "checkedFlagConnectivity") (by unfold smallMapMod; wram_module_mem))
    hAdj hBfs hDist
  have hLocal := checkedLocalLabels_meets (w := w)
    (hMap.get (n := "checkedLocalLabels") (by unfold smallMapMod; wram_module_mem))
  have hLabPair := checkedLabelPair_meets
    (hMap.get (n := "checkedLabelPair") (by unfold smallMapMod; wram_module_mem)) hOrbit
  have hLabRow := checkedLabelRow_meets
    (hMap.get (n := "checkedLabelRow") (by unfold smallMapMod; wram_module_mem)) hLabPair
  have hUnique := checkedUniqueLabels_meets
    (hMap.get (n := "checkedUniqueLabels") (by unfold smallMapMod; wram_module_mem)) hLabRow
  have hRendMap := checkedRenditionMap_meets
    (hMap.get (n := "checkedRenditionMap") (by unfold smallMapMod; wram_module_mem))
    hInv hPair hConn hEuler hLocal hUnique
  have hRawMap := checkedRawRenditionMap_meets
    (hMap.get (n := "checkedRawRenditionMap") (by unfold smallMapMod; wram_module_mem))
    hInv hRendMap
  have hMapBlock := checkedMapInBlock_meets
    (hMap.get (n := "checkedMapInBlock") (by unfold smallMapMod; wram_module_mem)) hFill hRawMap
  have hPeriod := checkedFacePeriod_meets (w := w)
    (hMap.get (n := "checkedFacePeriod") (by unfold smallMapMod; wram_module_mem))
  have hConsume := consumeFaceLabel_meets (w := w)
    (hMap.get (n := "consumeFaceLabel") (by unfold smallMapMod; wram_module_mem))
  have hMatch := matchFaceLabels_meets
    (hMap.get (n := "matchFaceLabels") (by unfold smallMapMod; wram_module_mem)) hConsume
  have hAround := checkedAppearsAround_meets
    (hMap.get (n := "checkedAppearsAround") (by unfold smallMapMod; wram_module_mem))
    hOrbit hPeriod hMatch
  have hPorts := writePortCodes_meets (w := w)
    (hMap.get (n := "writePortCodes") (by unfold smallMapMod; wram_module_mem))
  have hOuter := checkedOuterFace_meets
    (hMap.get (n := "checkedOuterFace") (by unfold smallMapMod; wram_module_mem)) hPorts hAround
  have hAbsent := checkedFaceAbsent_meets
    (hMap.get (n := "checkedFaceAbsent") (by unfold smallMapMod; wram_module_mem)) hOrbit
  have hDistinct := checkedDistinctFaces_meets
    (hMap.get (n := "checkedDistinctFaces") (by unfold smallMapMod; wram_module_mem)) hAbsent
  exact ⟨hMapEnd, hMapBlock, hPorts, hAround, hOuter, hDistinct⟩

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
  have hFind : p.procs[idx "find"]? = some WordRAM.Std.find :=
    hStd.get (n := "find") (by unfold smallStdMod; wram_module_mem)
  have hFill : p.procs[idx "fill"]? = some WordRAM.Std.fill :=
    hStd.get (n := "fill") (by unfold smallStdMod; wram_module_mem)
  have hCellEnd := checkedCellEnd_meets
    (hRend.get (n := "checkedCellEnd") (by unfold smallRendMod; wram_module_mem)) hList
  have hCellsEnd := checkedCellsEnd_meets hw
    (hRend.get (n := "checkedCellsEnd") (by unfold smallRendMod; wram_module_mem)) hCellEnd
  have hRendTail := checkedRenditionTail_meets
    (hRend.get (n := "checkedRenditionTail") (by unfold smallRendMod; wram_module_mem)) hCellsEnd
  have hRendLayout := checkedRenditionLayout_meets
    (hRend.get (n := "checkedRenditionLayout") (by unfold smallRendMod; wram_module_mem))
    hMapEnd hRendTail
  have hCellEdge := checkedCellEdge_meets (w := w)
    (hRend.get (n := "checkedCellEdge") (by unfold smallRendMod; wram_module_mem)) hFind
  have hCellEdges := checkedCellEdges_meets
    (hRend.get (n := "checkedCellEdges") (by unfold smallRendMod; wram_module_mem)) hCellEdge
  have hSubset := checkedListSubset_meets (w := w)
    (hRend.get (n := "checkedListSubset") (by unfold smallRendMod; wram_module_mem)) hFind
  have hAllBelow := checkedAllBelow_meets (w := w)
    (hRend.get (n := "checkedAllBelow") (by unfold smallRendMod; wram_module_mem))
  have hRendCell := checkedRenditionCell_meets
    (hRend.get (n := "checkedRenditionCell") (by unfold smallRendMod; wram_module_mem))
    hVerts hSubset hAllBelow hCellEdges hPorts hAround
  have hWriteMask := writeMaskedEdge_meets (w := w)
    (hRend.get (n := "writeMaskedEdge") (by unfold smallRendMod; wram_module_mem)) hFind
  have hBuildMask := buildMaskedEdges_meets
    (hRend.get (n := "buildMaskedEdges") (by unfold smallRendMod; wram_module_mem)) hWriteMask
  have hDepthCtx := writeDepthContext_meets (w := w)
    (hRend.get (n := "writeDepthContext") (by unfold smallRendMod; wram_module_mem))
  have hVortexScan := vortexWordScan_meets
    (hRend.get (n := "scanDepthLengths") (by unfold smallRendMod; wram_module_mem))
    (hRend.get (n := "scanDepthCand") (by unfold smallRendMod; wram_module_mem))
    (hRend.get (n := "checkDepthCandidate") (by unfold smallRendMod; wram_module_mem))
    hFill hInc hTagCrooked
  have hCellDepth := checkedCellDepth_meets
    (hRend.get (n := "checkedCellDepth") (by unfold smallRendMod; wram_module_mem))
    hFill hBuildMask hDepthCtx hVortexScan
  have hIsNode := checkedIsNode_meets (w := w)
    (hRend.get (n := "checkedIsNode") (by unfold smallRendMod; wram_module_mem)) hFind
  have hNodePorts := checkedCellNodePorts_meets
    (hRend.get (n := "checkedCellNodePorts") (by unfold smallRendMod; wram_module_mem)) hIsNode hFind
  have hPackedCell := checkedPackedCell_meets
    (hRend.get (n := "checkedPackedCell") (by unfold smallRendMod; wram_module_mem))
    hRendCell hCellDepth hNodePorts
  have hNonCenter := nonCenterCell_meets hw
    (hRend.get (n := "nonCenterCell") (by unfold smallRendMod; wram_module_mem))
  have hPackedCells := checkedPackedCells_meets
    (hRend.get (n := "checkedPackedCells") (by unfold smallRendMod; wram_module_mem))
    hNonCenter hPackedCell hCellEnd
  have hCellsFaces := checkedRenditionCellsAndFaces_meets
    (hRend.get (n := "checkedRenditionCellsAndFaces") (by unfold smallRendMod; wram_module_mem))
    hPackedCells hDistinct
  have hCellMem := checkedCellMember_meets (w := w)
    (hRend.get (n := "checkedCellMember") (by unfold smallRendMod; wram_module_mem)) hFind
  have hCountOwn := countCellOwners_meets
    (hRend.get (n := "countCellOwners") (by unfold smallRendMod; wram_module_mem)) hCellMem hCellEnd
  have hOwner := checkedRenditionOwner_meets
    (hRend.get (n := "checkedRenditionOwner") (by unfold smallRendMod; wram_module_mem))
    hIsNode hCountOwn
  have hOwners := checkedRenditionOwners_meets
    (hRend.get (n := "checkedRenditionOwners") (by unfold smallRendMod; wram_module_mem)) hOwner
  have hDecoded := checkedDecodedRendition_meets
    (hRend.get (n := "checkedDecodedRendition") (by unfold smallRendMod; wram_module_mem))
    hOuter hCellsFaces hOwners
  have hArrays := checkedRenditionArrays_meets
    (hRend.get (n := "checkedRenditionArrays") (by unfold smallRendMod; wram_module_mem))
    hMapBlock hDecoded
  exact checkedTaggedRendition_meets
    (hRend.get (n := "checkedTaggedRendition") (by unfold smallRendMod; wram_module_mem))
    hRendLayout hArrays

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
    hSearch.get (n := "smallSocietySearch") (by unfold smallSearchMod; wram_module_mem)
  by_cases hw : 1 < 2 ^ w
  · have hFill : p.procs[idx "fill"]? = some WordRAM.Std.fill :=
      hStd.get (n := "fill") (by unfold smallStdMod; wram_module_mem)
    have hInc := advanceDigitArray_meets (w := w)
      (hSearch.get (n := "advanceDigitArray") (by unfold smallSearchMod; wram_module_mem))
    obtain ⟨hList, hVerts, hTagCrooked⟩ := smallTx_meets hw hStd hTx hInc
    obtain ⟨hMapEnd, hMapBlock, hPorts, hAround, hOuter, hDistinct⟩ := smallMap_meets hStd hMap
    have hTagRend := smallRend_meets hw hStd hRend hList hVerts hTagCrooked hInc
      hMapEnd hMapBlock hPorts hAround hOuter hDistinct
    have hCheck := smallSocietyCheck_meets
      (hSearch.get (n := "smallSocietyCheck") (by unfold smallSearchMod; wram_module_mem))
      hTagRend hTagCrooked hFill
    have hCand := checkSmallCandidate_meets
      (hSearch.get (n := "checkSmallCandidate") (by unfold smallSearchMod; wram_module_mem)) hCheck
    have hScanCand := scanFirstCandidate_meets
      (hSearch.get (n := "scanOuterCand") (by unfold smallSearchMod; wram_module_mem)) hCand hInc
    have hScanFirst := scanFirstAnswer_meets
      (hSearch.get (n := "scanFirstAnswer") (by unfold smallSearchMod; wram_module_mem))
      hFill hScanCand
    have hCtx := writeSmallSearchContext_meets (w := w)
      (hSearch.get (n := "writeSmallSearchContext") (by unfold smallSearchMod; wram_module_mem))
    have hEnd := smallSearchEnd_meets (w := w)
      (hSearch.get (n := "smallSearchEnd") (by unfold smallSearchMod; wram_module_mem))
    refine smallSocietySearch_meets hEntryP hCtx hScanFirst hEnd ?_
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

local macro "cf_step " x:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    intro _idx _j _hj
    simp only [$x, Stmt.Calls, Wram.calls_forUp, Wram.calls_forRange,
      false_or, or_false, or_self] at _hj
    repeat (first
      | exact False.elim _hj
      | exact Wram.exists_callsForward_of_eq _hj (by decide +kernel) (by decide +kernel)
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
  have hmem : (smallSocietyCallOrder.all fun n => decide (n ∈ smallSocietyMod.names)) = true := by
    decide +kernel
  intro n hn
  have h1 : n ∈ smallSocietyMod.names := by
    simpa using List.all_eq_true.mp hmem n hn
  obtain ⟨⟨n', b⟩, hpb, rfl⟩ := List.mem_map.mp h1
  exact ⟨smallSocietyMod, List.mem_cons_self, b, hpb, hall (n', b) hpb⟩

private theorem smallSocietyMod_depthOk :
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ) (ω : ℕ → Bool) (r : ℕ)
      (args : List Expr) (st : State), smallSocietyMod.Placed p idx →
        Wram.DepthOk w p ω smallSocietyCallOrder.length
          (.call r (idx "smallSocietySearch") args) st := by
  intro w p idx ω r args st hp
  have hpl : ∀ m ∈ [smallSocietyMod], m.Placed p idx := by simpa using hp
  exact smallSocietyMod_callsForward.depthOk hpl "smallSocietySearch" (by decide) r args st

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
