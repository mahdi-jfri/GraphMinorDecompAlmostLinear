module

public import MinorDecomp.Drivers.SplitAlmostLinear
public import MinorDecomp.Drivers.SplitPolyBounds
public import MinorDecomp.Drivers.SplitSubMods
import WordRAM.Sep.Tactic

/-!
# Linked deterministic module for Lemma 5.1 (`SplitModule`)

Links all procedures of **Lemma 5.1 (`Split`, Section 5)** together with the
imported modules `Lean`, `RootedMinor`, and `Surface` into a single deterministic `Module String`
(`splitMod`) with distinct procedure names, and proves the top-level contract reduction:

```lean
theorem splitContract_of_contracts :
    LeanContract → RootedMinorContract → SurfaceContract → SplitContract
```

The single deterministic module handles every target graph `H` and local graph `J` at run time
with no parameter-dependent word-size assumptions, linear drawing encoding size `L(H)`,
`AlmostLinear` time/space budgets, a capped polynomial-space threshold tester (`splitFits`), and
a runtime evaluator (`splitBound`) for `(R, β)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Flow

/-! ## 1. Driver module and full linked module `splitMod` -/

/-- Driver-level procedures of `Split` (referencing `Lean`, `RootedMinor`, and `Surface`
through the disjoint prefixes `"lean:"`, `"rm:"`, and `"surf:"`). -/
def splitDriverMod (leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound : String) :
    Module String :=
  ⟨[("splitMain", fun idx => splitMain (idx "splitZeroCase") (idx "splitMainPrefix") (idx "splitMainBack")),
    ("splitMainBack", fun idx => splitMainBack (idx "splitFindCentroid") (idx "splitMainDispatch")),
    ("splitMainPrefix", fun idx => splitMainPrefix (idx "splitMainHR") (idx ("lean:" ++ leanEntry))
      (idx "splitWriteMeta5")),
    ("splitMainHR", fun idx => splitMainHR (idx ("surf:" ++ surfBound)) (idx "splitComputeHR")),
    ("splitWriteMeta5", fun _ => splitWriteMeta5),
    ("splitMainDispatch", fun idx => splitMainDispatch (idx "splitSmallBranch") (idx "splitLargeBranch")),
    ("splitLargeBranch", fun idx => splitLargeBranch (idx "splitLargeStage1") (idx "splitLargeStage2AB")),
    ("splitLargeStage2AB", fun idx => splitLargeStage2AB (idx "splitLargeStage2A") (idx "splitLargeStage2B")),
    ("splitLargeStage1", fun idx => splitLargeStage1 (idx "splitMulPow") (idx "genTopRowAllowed")
      (idx ("rm:" ++ rmQuery)) (idx "splitLargeStage1B")),
    ("splitLargeStage1B", fun idx => splitLargeStage1B (idx "splitSkipConcreteRow") (idx "extractWall")
      (idx ("surf:" ++ surfEntry))),
    ("splitLargeStage2A", fun idx => splitLargeStage2A (idx "splitComputeL61Space") (idx "lemma61Main")
      (idx "splitLargeStage2AHc")),
    ("splitLargeStage2AHc", fun idx => splitLargeStage2AHc (idx "splitFindHeavyComp")),
    ("splitComputeL61Space", fun idx => splitComputeL61Space (idx "splitClog2")),
    ("splitLargeStage2B", fun idx => splitLargeStage2B (idx "splitLargeStage2BCall")),
    ("splitLargeStage2BCall", fun idx => splitLargeStage2BCall (idx "lemma71Main")
      (idx "splitLargeStage2BEmit")),
    ("splitLargeStage2BEmit", fun idx => splitLargeStage2BEmit (idx "copy")),
    ("splitSmallBranch", fun idx => splitSmallBranch (idx "splitSmallBranchCall")),
    ("splitSmallBranchCall", fun idx => splitSmallBranchCall (idx "splitSmallBag")),
    ("splitFindCentroid", fun idx => splitFindCentroid (idx "splitScanAllBags") (idx "copy")
      (idx "incBuild") (idx "fill") (idx "centroidBagWt") (idx "centroidBfs")
      (idx "centroidSubtreeSums") (idx "splitCentroidWalk") (idx "l71AppendUnseen")),
    ("splitScanAllBags", fun idx => splitScanAllBags (idx "splitScanOneBag")),
    ("splitScanOneBag", fun _ => splitScanOneBag),
    ("splitCentroidWalk", fun idx => splitCentroidWalk (idx "splitCentroidStep")),
    ("splitCentroidStep", fun _ => splitCentroidStep),
    ("genTopRowAllowed", fun idx => genTopRowAllowed (idx "splitMulPow") (idx "emitGridGraph")
      (idx "checkCodeTopRow") (idx "emitOneGridRow")),
    ("emitGridGraph", fun _ => emitGridGraph),
    ("checkCodeTopRow", fun idx => checkCodeTopRow (idx "fill")),
    ("emitOneGridRow", fun idx => emitOneGridRow (idx "copy")),
    ("splitBound", fun idx => splitBound (idx ("surf:" ++ surfBound)) (idx "splitForcingBound")),
    ("splitForcingBound", fun idx => splitForcingBound (idx "splitMulPow")),
    ("splitMulPow", fun _ => splitMulPow),
    ("splitFits", fun idx => splitFits (idx ("surf:" ++ surfFits)) (idx ("surf:" ++ surfBound))
      (idx "splitCheckParams") (idx ("lean:" ++ leanFits)) (idx ("rm:" ++ rmFits))),
    ("splitCheckParams", fun idx => splitCheckParams (idx "forcingMulPow") (idx "cappedForcingBound")),
    ("forcingMulPow", fun _ => forcingMulPow),
    ("cappedForcingBound", fun idx => cappedForcingBound (idx "forcingMulPow"))]⟩

/-- Static list of all internal modules of `Split` (independent of external contracts). -/
def splitStaticMods (leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound : String) :
    List (Module String) :=
  splitDriverMod leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound :: splitBaseModList

/-- Single bundled deterministic `Module String` implementing `SplitContract` from
`(mLean, mRM, mSurf)`. -/
def splitMod (leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound : String)
    (mLean mRM mSurf : Module String) : Module String :=
  ⟨linkProcs (splitStaticMods leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound ++
    [renameModule ("lean:" ++ ·) mLean,
     renameModule ("rm:" ++ ·) mRM,
     renameModule ("surf:" ++ ·) mSurf])⟩

private theorem splitDriverMod_noRand (le lf rq rf se sf sb : String) :
    (splitDriverMod le lf rq rf se sf sb).NoRand := by
  unfold splitDriverMod; wram_no_rand

private theorem splitMod_noRand {le lf rq rf se sf sb : String}
    {mLean mRM mSurf : Module String}
    (hl : mLean.NoRand) (hrm : mRM.NoRand) (hs : mSurf.NoRand) :
    (splitMod le lf rq rf se sf sb mLean mRM mSurf).NoRand := by
  intro q hq idx
  simp only [splitMod, linkProcs, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  obtain ⟨m, hm, hqm⟩ := hq
  rcases hm with hm | (rfl | rfl | rfl)
  · simp only [splitStaticMods, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact splitDriverMod_noRand le lf rq rf se sf sb q hqm idx
    · exact splitBaseModList_noRand m hm q hqm idx
  · exact renameModule_noRand _ hl q hqm idx
  · exact renameModule_noRand _ hrm q hqm idx
  · exact renameModule_noRand _ hs q hqm idx

private theorem prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem splitStaticMods_names_eq (le lf rq rf se sf sb : String) :
    linkNames (splitStaticMods le lf rq rf se sf sb) =
    (splitDriverMod "" "" "" "" "" "" "").names ++
    (splitHelpersMod.names ++ (wallExtractMod.names ++ (lemma71Mod.names ++
     (lemma61Mod.names ++ (lemma61ChordsMod.names ++ (torsoBuildMod.names ++
      (mapCompressMod.names ++ (orderedBagsMod.names ++ (centroidMod.names ++
       (flowMod.names ++ (wramGraphMod.names ++ (arrayMod.names ++ stackMod.names)))))))))))) := by
  simp only [linkNames, linkProcs, splitStaticMods, splitBaseModList, Module.names,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  rfl

private def splitChunk1 : List String :=
  ["splitMain", "splitMainBack", "splitMainPrefix", "splitMainHR", "splitWriteMeta5",
   "splitMainDispatch", "splitLargeBranch", "splitLargeStage2AB", "splitLargeStage1",
   "splitLargeStage1B", "splitLargeStage2A", "splitLargeStage2AHc", "splitComputeL61Space",
   "splitLargeStage2B", "splitLargeStage2BCall", "splitLargeStage2BEmit", "splitSmallBranch",
   "splitSmallBranchCall", "splitFindCentroid", "splitScanAllBags", "splitScanOneBag",
   "splitCentroidWalk", "splitCentroidStep", "genTopRowAllowed", "emitGridGraph",
   "checkCodeTopRow", "emitOneGridRow", "splitBound", "splitForcingBound", "splitMulPow",
   "splitFits", "splitCheckParams", "forcingMulPow", "cappedForcingBound"]

private def splitChunk2 : List String :=
  ["splitComputeHR", "splitZeroCase", "splitSmallBag", "splitSkipConcreteRow", "splitClog2",
   "splitAccumWeights", "splitFindHeavyId", "splitCollectKD", "splitFindHeavyComp",
   "weMarkBranch", "weScanBranches", "weScanTrees", "weIsCorner", "weRecordEdge",
   "weFillHorizRow", "weFillHoriz", "weFillVertRow", "weFillVert", "weBranchBuildLoc",
   "weBranchClearLoc", "weBfsRelax", "weBranchBfs", "weTraceMark", "weTraceToMark",
   "weTraceToVert", "weCopyArmFlat", "weStoreArm", "weBranchDeg2", "weBranchDeg3",
   "weProcessBranchDeg23", "weProcessOneBranch", "weProcessAllBranches", "weEmitOnePath",
   "weEmitWall", "extractWall"]

private def splitChunk3 : List String :=
  ["l71AppendUnseen", "l71CountSurv", "l71SkipVortex", "l71ScanVortices", "l71BuildBaseQuery",
   "l71BuildRestMap", "l71CollectOneVortEdges", "l71CollectVortEdges", "l71CopyMarkedSlice",
   "l71CopyMarkedEdges", "l71EmitSites", "l71EmitDedupVerts", "l71EmitKeptEdges",
   "l71EmitOneOldBag", "l71EmitMergedBagRange", "l71EmitMergedBags", "l71EmitOneVortex",
   "l71EmitAllVortices", "l71Stage1Apex", "l71Stage2Map", "l71Stage3Vortices", "lemma71Main",
   "vortDedupVerts", "vortMapEdges", "vortClearVmap", "vortBuildLoc", "vortEmitCliqueFrom",
   "vortEmitCliqueBag", "vortEmitEdgesLoop", "vortEmitBagsLoop", "vortEmitOne",
   "vortProcessOne", "lemma61VortLoop", "lemma61MarkNodes", "lemma61Main"]

private def splitChunk4 : List String :=
  ["mapAddEdge", "ordFindPorts", "ordCellDrawOne", "ordCellsDrawLoop", "mapLoadNode",
   "mapMarkRealList", "mapPackBase", "ordCellsBuildMap",
   "tbEmitPairsFrom", "tbEmitRange", "tbEmitInduced", "tbEmitCompCliques", "tbEmitCand",
   "tbBuildCand", "tbShadowAndCopy", "buildTorsoEdges", "mqStampF", "mqScanQ",
   "markQueryEdgesInF",
   "mapSkipDead", "mapSpliceEval", "mapSpliceWrite", "mapSpliceEdge", "mapFloodVisit",
   "mapFloodOrbit", "mapFillSlice", "mapBuildNewIdx", "mapCompactArr", "mapCompact",
   "mapLabelOrbits", "mapSeedPred", "mapSeedVortices", "mapBfsForest", "mapApplyStep",
   "mapApplyForest", "mapRemapFaces", "mapLoadEnc", "mapPass1Setup", "mapPass1Finish",
   "mapPass1", "mapPass2Setup", "mapPass2Finish", "mapPass2", "mapCompress"]

private def splitChunk5 : List String :=
  ["ordInitRange", "ordMarkList", "ordLeafWrite", "ordBuildMarkB", "ordRenumber",
   "ordMapList", "ordClassifyEdge", "ordSplitEdgesCount", "ordSplitEdgesWrite",
   "ordMarkAllRet", "ordCollectMarked", "ordLeafStep", "ordRunCutFlow", "ordRunCutMark",
   "ordRunCut", "ordBuildRenum", "ordBuildGraphs", "ordBuildMapsSide", "ordBuildMaps",
   "ordBuildChildren", "ordSplitStep", "ordRec", "orderedBagsMain",
   "centroidBagWt", "centroidBfsScan", "centroidBfs", "centroidSubtreeSums",
   "centroidStep", "centroidWalk", "centroid",
   "flowBfsScanOut", "flowBfsRound", "flowAugRemove", "flowAugAdd",
   "flowWriteOnePath", "flowWritePaths", "flowWriteSep", "disjointPaths",
   "incCount", "incFill", "incBuild", "compScan", "components", "compOffScan", "compOffBfs",
   "compOffLoop", "compOff", "inducedSubgraph", "growEdgeKeep", "growSubgraph",
   "shadowScan", "simpleShadow",
   "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
   "stackNew", "stackPush", "stackPop", "stackSize", "queueNew", "enqueue", "dequeue", "queueSize"]

private lemma splitDriverMod_names_eq (le lf rq rf se sf sb : String) :
    (splitDriverMod le lf rq rf se sf sb).names = splitChunk1 := rfl

private lemma splitStaticMods_names_chunks (le lf rq rf se sf sb : String) :
    linkNames (splitStaticMods le lf rq rf se sf sb) =
      splitChunk1 ++ (splitChunk2 ++ (splitChunk3 ++ (splitChunk4 ++ splitChunk5))) := by
  rw [splitStaticMods_names_eq]
  simp only [splitChunk1, splitChunk2, splitChunk3, splitChunk4, splitChunk5, Module.names,
    splitDriverMod, splitHelpersMod, wallExtractMod, lemma71Mod, lemma61Mod, lemma61ChordsMod,
    torsoBuildMod, mapCompressMod, orderedBagsMod, centroidMod, flowMod, wramGraphMod, incMod,
    compMod, compOffMod, inducedMod, simpleShadowMod, arrayMod, stackMod, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]

private def listsDisjoint (a b : List String) : Bool :=
  a.all (fun x => !b.elem x)

private lemma listsDisjoint_sound {a b : List String} (h : listsDisjoint a b = true) :
    ∀ x ∈ a, ∀ y ∈ b, x ≠ y := by
  intro x hx y hy hxy
  subst hxy
  have h1 := List.all_eq_true.mp h x hx
  simp [hy] at h1

private def noColonList (a : List String) : Bool :=
  a.all (fun x => !x.toList.elem ':')

private lemma noColonList_sound {a : List String} (h : noColonList a = true) :
    ∀ x ∈ a, ':' ∉ x.toList := by
  intro x hx hmem
  have h1 := List.all_eq_true.mp h x hx
  simp [hmem] at h1

private def splitChunk5a : List String := splitChunk5.take 38
private def splitChunk5b : List String := splitChunk5.drop 38

private lemma splitChunk5_eq : splitChunk5 = splitChunk5a ++ splitChunk5b :=
  (List.take_append_drop 38 splitChunk5).symm

private lemma splitChunk5_nodup : splitChunk5.Nodup := by
  rw [splitChunk5_eq]
  refine List.nodup_append.mpr ⟨nodup_of_check (by decide), nodup_of_check (by decide),
    listsDisjoint_sound (by decide)⟩

private theorem splitStaticMods_names_nodup (le lf rq rf se sf sb : String) :
    (linkNames (splitStaticMods le lf rq rf se sf sb)).Nodup := by
  rw [splitStaticMods_names_chunks]
  have h1 : splitChunk1.Nodup := nodup_of_check (by decide)
  have h2 : splitChunk2.Nodup := nodup_of_check (by decide)
  have h3 : splitChunk3.Nodup := nodup_of_check (by decide)
  have h4 : splitChunk4.Nodup := nodup_of_check (by decide)
  have h5 : splitChunk5.Nodup := splitChunk5_nodup
  have d45 : ∀ x ∈ splitChunk4, ∀ y ∈ splitChunk5, x ≠ y := fun x hx y hy => by
    rw [splitChunk5_eq] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk4 splitChunk5a = true) x hx y hy
    · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk4 splitChunk5b = true) x hx y hy
  have h45 : (splitChunk4 ++ splitChunk5).Nodup := List.nodup_append.mpr ⟨h4, h5, d45⟩
  have h345 : (splitChunk3 ++ (splitChunk4 ++ splitChunk5)).Nodup := by
    refine List.nodup_append.mpr ⟨h3, h45, fun x hx y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk3 splitChunk4 = true) x hx y hy
    · rw [splitChunk5_eq] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk3 splitChunk5a = true) x hx y hy
      · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk3 splitChunk5b = true) x hx y hy
  have h2345 : (splitChunk2 ++ (splitChunk3 ++ (splitChunk4 ++ splitChunk5))).Nodup := by
    refine List.nodup_append.mpr ⟨h2, h345, fun x hx y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk2 splitChunk3 = true) x hx y hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk2 splitChunk4 = true) x hx y hy
      · rw [splitChunk5_eq] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk2 splitChunk5a = true) x hx y hy
        · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk2 splitChunk5b = true) x hx y hy
  refine List.nodup_append.mpr ⟨h1, h2345, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk1 splitChunk2 = true) x hx y hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk1 splitChunk3 = true) x hx y hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk1 splitChunk4 = true) x hx y hy
      · rw [splitChunk5_eq] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk1 splitChunk5a = true) x hx y hy
        · exact listsDisjoint_sound (by decide : listsDisjoint splitChunk1 splitChunk5b = true) x hx y hy

private theorem splitStaticMods_no_colon (le lf rq rf se sf sb : String) :
    ∀ x ∈ linkNames (splitStaticMods le lf rq rf se sf sb), ':' ∉ x.toList := by
  rw [splitStaticMods_names_chunks]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact noColonList_sound (by decide : noColonList splitChunk1 = true) x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact noColonList_sound (by decide : noColonList splitChunk2 = true) x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact noColonList_sound (by decide : noColonList splitChunk3 = true) x hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact noColonList_sound (by decide : noColonList splitChunk4 = true) x hx
        · rw [splitChunk5_eq] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact noColonList_sound (by decide : noColonList splitChunk5a = true) x hx
          · exact noColonList_sound (by decide : noColonList splitChunk5b = true) x hx

private theorem splitStaticMods_no_external_prefix (le lf rq rf se sf sb : String) :
    ∀ x ∈ linkNames (splitStaticMods le lf rq rf se sf sb),
      (∀ z, x ≠ "lean:" ++ z) ∧ (∀ z, x ≠ "rm:" ++ z) ∧ (∀ z, x ≠ "surf:" ++ z) := by
  intro x hx
  have hnc := splitStaticMods_no_colon le lf rq rf se sf sb x hx
  refine ⟨fun z heq => hnc ?_, fun z heq => hnc ?_, fun z heq => hnc ?_⟩ <;>
    (rw [heq, String.toList_append]; simp)

private theorem ne_of_distinct_prefix {p₁ p₂ : String} (hdiff : ∀ a b, p₁ ++ a ≠ p₂ ++ b)
    {m₁ m₂ : Module String} :
    ∀ x ∈ (renameModule (p₁ ++ ·) m₁).names, ∀ y ∈ (renameModule (p₂ ++ ·) m₂).names, x ≠ y := by
  intro x hx y hy
  rw [renameModule_names] at hx hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact hdiff a b

private theorem splitMod_names_nodup {le lf rq rf se sf sb : String}
    {mLean mRM mSurf : Module String}
    (hl : mLean.names.Nodup) (hrm : mRM.names.Nodup) (hs : mSurf.names.Nodup) :
    (splitMod le lf rq rf se sf sb mLean mRM mSurf).names.Nodup := by
  have hnames : (splitMod le lf rq rf se sf sb mLean mRM mSurf).names =
      linkNames (splitStaticMods le lf rq rf se sf sb) ++
      ((renameModule ("lean:" ++ ·) mLean).names ++
       ((renameModule ("rm:" ++ ·) mRM).names ++
        (renameModule ("surf:" ++ ·) mSurf).names)) := by
    simp [splitMod, Module.names, linkNames, linkProcs, List.map_append]
  rw [hnames]
  have hndS := splitStaticMods_names_nodup le lf rq rf se sf sb
  have hndL := renameModule_names_nodup (prefix_injective "lean:") hl
  have hndR := renameModule_names_nodup (prefix_injective "rm:") hrm
  have hndU := renameModule_names_nodup (prefix_injective "surf:") hs
  have hdisjLR : ∀ a b : String, "lean:" ++ a ≠ "rm:" ++ b := fun a b h => by
    have := congrArg String.toList h; simp [String.toList_append] at this
  have hdisjLU : ∀ a b : String, "lean:" ++ a ≠ "surf:" ++ b := fun a b h => by
    have := congrArg String.toList h; simp [String.toList_append] at this
  have hdisjRU : ∀ a b : String, "rm:" ++ a ≠ "surf:" ++ b := fun a b h => by
    have := congrArg String.toList h; simp [String.toList_append] at this
  have hndRU : ((renameModule ("rm:" ++ ·) mRM).names ++
      (renameModule ("surf:" ++ ·) mSurf).names).Nodup :=
    List.nodup_append.mpr ⟨hndR, hndU, ne_of_distinct_prefix hdisjRU⟩
  have hndLRU : ((renameModule ("lean:" ++ ·) mLean).names ++
      ((renameModule ("rm:" ++ ·) mRM).names ++
       (renameModule ("surf:" ++ ·) mSurf).names)).Nodup := by
    refine List.nodup_append.mpr ⟨hndL, hndRU, fun x hx y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact ne_of_distinct_prefix hdisjLR x hx y hy
    · exact ne_of_distinct_prefix hdisjLU x hx y hy
  refine List.nodup_append.mpr ⟨hndS, hndLRU, fun x hx y hy => ?_⟩
  have ⟨hnoL, hnoR, hnoU⟩ := splitStaticMods_no_external_prefix le lf rq rf se sf sb x hx
  rcases List.mem_append.mp hy with hy | hy
  · rw [renameModule_names] at hy; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact hnoL z
  · rcases List.mem_append.mp hy with hy | hy
    · rw [renameModule_names] at hy; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact hnoR z
    · rw [renameModule_names] at hy; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact hnoU z

private theorem placed_mem_splitMod {le lf rq rf se sf sb : String}
    {mLean mRM mSurf : Module String} {p : Program} {idx : String → ℕ}
    (hpl : (splitMod le lf rq rf se sf sb mLean mRM mSurf).Placed p idx)
    {m : Module String}
    (hm : m ∈ splitStaticMods le lf rq rf se sf sb ++
      [renameModule ("lean:" ++ ·) mLean, renameModule ("rm:" ++ ·) mRM,
       renameModule ("surf:" ++ ·) mSurf]) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## 2. Wiring `splitMain`, `splitFits`, and `splitBound` -/

private theorem splitMod_meets_main {w : ℕ} {p : Program} {idx : String → ℕ}
    {le lf rq rf se sf sb : String} {mLean mRM mSurf : Module String}
    {P : SplitBudgetParams}
    (hK_cent : P.K_cent = splitK_cent) (hK_tb : P.K_tb = splitK_tb)
    (hK_we : P.K_we = splitK_we) (hK_41 : P.K_41 = splitK_41)
    (hK_hc : P.K_hc = splitK_hc) (hK_51 : P.K_51 = splitK_51)
    (hσ10 : ∀ t, 10 ≤ P.σ t) (hQge : ∀ t, 3 * P.σ t + 5 ≤ P.Q t)
    (hpl : (splitMod le lf rq rf se sf sb mLean mRM mSurf).Placed p idx)
    (hlean : Meets w p (idx ("lean:" ++ le)) (leanSpec w P.C_lean P.C'_lean))
    (hrm : Meets w p (idx ("rm:" ++ rq)) (rootedQuerySpec w P.T_rm))
    (hsurf : Meets w p (idx ("surf:" ++ se)) (surfaceSpec w P.Q P.σ P.T_s))
    (hsb : Meets w p (idx ("surf:" ++ sb)) (surfaceBoundSpec w P.σ P.Q P.T_sb)) :
    Meets w p (idx "splitMain") (splitSpec w (splitROf P.σ P.Q) (splitBetaOf P.σ P.Q)
      (splitLinFactorOf P.σ P.Q) (splitMainBudget P)) := by
  have hdrv : (splitDriverMod le lf rq rf se sf sb).Placed p idx :=
    placed_mem_splitMod hpl (by simp [splitStaticMods])
  by_cases hw : 1 < 2 ^ w
  · have hsh : splitHelpersMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hwe : wallExtractMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hl71 : lemma71Mod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hl61 : lemma61Mod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hch : lemma61ChordsMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have htb : torsoBuildMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hmc : mapCompressMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have ho : orderedBagsMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hcent : centroidMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hfl : flowMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hg : wramGraphMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have ha : arrayMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hs : stackMod.Placed p idx := placed_mem_splitMod hpl (by simp [splitStaticMods, splitBaseModList])
    have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by simp [arrayMod]))
    have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by simp [arrayMod]))
    have hmark := ordMarkList_meets (w := w) (ho.get (n := "ordMarkList") (b := fun _ => ordMarkList) (by simp [orderedBagsMod]))
    have hinc := split_incBuild_meets hw hg ha
    have hpow := splitMulPow_meets (w := w) (hdrv.get (n := "splitMulPow") (b := fun _ => splitMulPow) (by simp [splitDriverMod]))
    have hforc := splitForcingBound_meets (hdrv.get (n := "splitForcingBound")
      (b := fun idx => splitForcingBound (idx "splitMulPow")) (by simp [splitDriverMod])) hpow
    have hchr := splitComputeHR_meets (hsh.get (n := "splitComputeHR")
      (b := fun idx => splitComputeHR (idx "splitForcingBound")) (by simp [splitHelpersMod])) hforc
    have hzero := splitZeroCase_meets (w := w) (hsh.get (n := "splitZeroCase") (b := fun _ => splitZeroCase) (by simp [splitHelpersMod]))
    have hwm := splitWriteMeta5_meets (w := w) (hdrv.get (n := "splitWriteMeta5") (b := fun _ => splitWriteMeta5) (by simp [splitDriverMod]))
    have hhr := splitMainHR_meets (hdrv.get (n := "splitMainHR")
      (b := fun idx => splitMainHR (idx ("surf:" ++ sb)) (idx "splitComputeHR")) (by simp [splitDriverMod])) hsb hchr
    have hpref := splitMainPrefix_meets (P := P) (hdrv.get (n := "splitMainPrefix")
      (b := fun idx => splitMainPrefix (idx "splitMainHR") (idx ("lean:" ++ le)) (idx "splitWriteMeta5")) (by simp [splitDriverMod]))
      hhr hlean hwm
    -- Centroid extraction
    have hscan1 := splitScanOneBag_meets (w := w) (hdrv.get (n := "splitScanOneBag") (b := fun _ => splitScanOneBag) (by simp [splitDriverMod]))
    have hscanA := splitScanAllBags_meets (hdrv.get (n := "splitScanAllBags")
      (b := fun idx => splitScanAllBags (idx "splitScanOneBag")) (by simp [splitDriverMod])) hscan1
    have hbagWt := centroidBagWt_meets (w := w) (hcent.get (n := "centroidBagWt") (b := fun _ => centroidBagWt) (by simp [centroidMod]))
    have hbfsSc := centroidBfsScan_meets (w := w) (hcent.get (n := "centroidBfsScan") (b := fun _ => centroidBfsScan) (by simp [centroidMod]))
    have hbfs := centroidBfs_meets (hcent.get (n := "centroidBfs") (b := fun idx => centroidBfs (idx "centroidBfsScan")) (by simp [centroidMod])) hbfsSc
    have hsums := centroidSubtreeSums_meets (w := w) (hcent.get (n := "centroidSubtreeSums") (b := fun _ => centroidSubtreeSums) (by simp [centroidMod]))
    have hcstep := splitCentroidStep_meets (w := w) (hdrv.get (n := "splitCentroidStep") (b := fun _ => splitCentroidStep) (by simp [splitDriverMod]))
    have hcwalk := splitCentroidWalk_meets (hdrv.get (n := "splitCentroidWalk")
      (b := fun idx => splitCentroidWalk (idx "splitCentroidStep")) (by simp [splitDriverMod])) hcstep
    have happ := l71AppendUnseen_meets (w := w) (hl71.get (n := "l71AppendUnseen") (b := fun _ => l71AppendUnseen) (by simp [lemma71Mod]))
    have hfc_raw := splitFindCentroid_meets (hdrv.get (n := "splitFindCentroid")
      (b := fun idx => splitFindCentroid (idx "splitScanAllBags") (idx "copy") (idx "incBuild")
        (idx "fill") (idx "centroidBagWt") (idx "centroidBfs") (idx "centroidSubtreeSums")
        (idx "splitCentroidWalk") (idx "l71AppendUnseen")) (by simp [splitDriverMod]))
      hscanA hcopy hinc hfill hbagWt hbfs hsums hcwalk happ
    have hfc : Meets w p (idx "splitFindCentroid") ((splitFindCentroidSpec w).withCost fun s _ =>
        P.K_cent * (s.J.n + s.D.encode.length + 1)) :=
      hfc_raw.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (by rw [hK_cent]; decide)
    -- Small branch
    have htb_m := (split_torsoBuild_meets hw htb hg ha).1
    have hsbBag_raw := splitSmallBag_meets (hsh.get (n := "splitSmallBag")
      (b := fun idx => splitSmallBag (idx "fill") (idx "ordMarkList") (idx "buildTorsoEdges") (idx "copy"))
      (by simp [splitHelpersMod])) hfill hmark htb_m hcopy
    have hsbBag : Meets w p (idx "splitSmallBag") ((splitSmallBagSpec w).withCost fun s _ =>
        (P.K_tb + 450) * ((7 * splitR s.σ s.Q + 1) * (s.J.size + 1) + s.X.length * s.X.length)) := by
      rw [hK_tb]; exact hsbBag_raw
    have hsCall := splitSmallBranchCall_meets (P := P) (hdrv.get (n := "splitSmallBranchCall")
      (b := fun idx => splitSmallBranchCall (idx "splitSmallBag")) (by simp [splitDriverMod])) hsbBag
    have hsmallB := splitSmallBranch_meets (P := P) (hdrv.get (n := "splitSmallBranch")
      (b := fun idx => splitSmallBranch (idx "splitSmallBranchCall")) (by simp [splitDriverMod])) hsCall
    -- Large branch Stage 1
    have hemitG := emitGridGraph_meets (w := w) (hdrv.get (n := "emitGridGraph") (b := fun _ => emitGridGraph) (by simp [splitDriverMod]))
    have hchkC := checkCodeTopRow_meets (hdrv.get (n := "checkCodeTopRow") (b := fun idx => checkCodeTopRow (idx "fill")) (by simp [splitDriverMod])) hfill
    have hemitR := emitOneGridRow_meets (hdrv.get (n := "emitOneGridRow") (b := fun idx => emitOneGridRow (idx "copy")) (by simp [splitDriverMod])) hcopy
    have hgenAl := genTopRowAllowed_meets (hdrv.get (n := "genTopRowAllowed")
      (b := fun idx => genTopRowAllowed (idx "splitMulPow") (idx "emitGridGraph") (idx "checkCodeTopRow")
        (idx "emitOneGridRow")) (by simp [splitDriverMod])) hpow hemitG hchkC hemitR
    have hskipR := splitSkipConcreteRow_meets (w := w) (hsh.get (n := "splitSkipConcreteRow") (b := fun _ => splitSkipConcreteRow) (by simp [splitHelpersMod]))
    have hwall : Meets w p (idx "extractWall") ((extractWallSpec w).withCost fun s _ =>
        P.K_we * (s.J.n + s.Q * s.Q + 1)) := by
      rw [hK_we]; exact split_wallExtract_meets hw hwe hg ha
    have hs1B := splitLargeStage1B_meets (hdrv.get (n := "splitLargeStage1B")
      (b := fun idx => splitLargeStage1B (idx "splitSkipConcreteRow") (idx "extractWall")
        (idx ("surf:" ++ se))) (by simp [splitDriverMod])) hskipR hwall hsurf
    have hs1 := splitLargeStage1_meets (hdrv.get (n := "splitLargeStage1")
      (b := fun idx => splitLargeStage1 (idx "splitMulPow") (idx "genTopRowAllowed")
        (idx ("rm:" ++ rq)) (idx "splitLargeStage1B")) (by simp [splitDriverMod]))
      hpow hgenAl hrm hs1B
    -- Large branch Stage 2A + 2B
    have hclog := splitClog2_meets (w := w) (hsh.get (n := "splitClog2") (b := fun _ => splitClog2) (by simp [splitHelpersMod]))
    have hsp41 := splitComputeL61Space_meets (hdrv.get (n := "splitComputeL61Space")
      (b := fun idx => splitComputeL61Space (idx "splitClog2")) (by simp [splitDriverMod])) hclog
    have hl61_m : Meets w p (idx "lemma61Main") ((lemma61Spec w).withCost fun s _ =>
        P.K_41 * lemma61CostShape s) := by
      rw [hK_41]; exact split_lemma61_meets hw hl61 hch ho hfl hg ha hs
    have hhc_m : Meets w p (idx "splitFindHeavyComp") ((splitFindHeavyCompSpec w).withCost fun s _ =>
        P.K_hc * (s.J.size + s.X.length + 1)) := by
      rw [hK_hc]; exact split_findHeavyComp_meets hw hsh hg ha
    have hs2AHc := splitLargeStage2AHc_meets (hdrv.get (n := "splitLargeStage2AHc")
      (b := fun idx => splitLargeStage2AHc (idx "splitFindHeavyComp")) (by simp [splitDriverMod])) hhc_m
    have hs2A := splitLargeStage2A_meets (hdrv.get (n := "splitLargeStage2A")
      (b := fun idx => splitLargeStage2A (idx "splitComputeL61Space") (idx "lemma61Main")
        (idx "splitLargeStage2AHc")) (by simp [splitDriverMod])) hsp41 hl61_m hs2AHc
    have hl71_m : Meets w p (idx "lemma71Main") ((lemma71Spec w).withCost fun s _ =>
        P.K_51 * lemma71CostShape s) := by
      rw [hK_51]; exact split_lemma71_meets hw hl71 htb hmc ho hg ha
    have hs2BEmit := splitLargeStage2BEmit_meets (hdrv.get (n := "splitLargeStage2BEmit")
      (b := fun idx => splitLargeStage2BEmit (idx "copy")) (by simp [splitDriverMod])) hcopy
    have hs2BCall := splitLargeStage2BCall_meets (hdrv.get (n := "splitLargeStage2BCall")
      (b := fun idx => splitLargeStage2BCall (idx "lemma71Main") (idx "splitLargeStage2BEmit"))
      (by simp [splitDriverMod])) hl71_m hs2BEmit
    have hs2B := splitLargeStage2B_meets (hdrv.get (n := "splitLargeStage2B")
      (b := fun idx => splitLargeStage2B (idx "splitLargeStage2BCall")) (by simp [splitDriverMod])) hs2BCall
    have hs2AB := splitLargeStage2AB_meets (hdrv.get (n := "splitLargeStage2AB")
      (b := fun idx => splitLargeStage2AB (idx "splitLargeStage2A") (idx "splitLargeStage2B"))
      (by simp [splitDriverMod])) hs2A hs2B
    have hlargeB := splitLargeBranch_meets (P := P) (hdrv.get (n := "splitLargeBranch")
      (b := fun idx => splitLargeBranch (idx "splitLargeStage1") (idx "splitLargeStage2AB"))
      (by simp [splitDriverMod])) hs1 hs2AB
    have hdisp := splitMainDispatch_meets (P := P) (hdrv.get (n := "splitMainDispatch")
      (b := fun idx => splitMainDispatch (idx "splitSmallBranch") (idx "splitLargeBranch"))
      (by simp [splitDriverMod])) hsmallB hlargeB
    have hback := splitMainBack_meets (P := P) (hdrv.get (n := "splitMainBack")
      (b := fun idx => splitMainBack (idx "splitFindCentroid") (idx "splitMainDispatch"))
      (by simp [splitDriverMod])) hfc hdisp
    exact splitMain_meets hσ10 hQge (hdrv.get (n := "splitMain")
      (b := fun idx => splitMain (idx "splitZeroCase") (idx "splitMainPrefix") (idx "splitMainBack"))
      (by simp [splitDriverMod])) hzero hpref hback
  · have hp := hdrv.get (n := "splitMain")
      (b := fun idx => splitMain (idx "splitZeroCase") (idx "splitMainPrefix") (idx "splitMainBack"))
      (by simp [splitDriverMod])
    sep_enter ⟨H, J, X, weights, r⟩ with _ _ _ _ _ _ _ _ _ _ _ _ _ hbudFit
    exfalso
    have : 200 ≤ splitMainBudget P H.encode J.size := by unfold splitMainBudget; wr_omega
    wr_omega

private theorem splitMod_mem_of_driver {le lf rq rf se sf sb : String}
    {mLean mRM mSurf : Module String} {name : String}
    (h : name ∈ (splitDriverMod le lf rq rf se sf sb).names) :
    name ∈ (splitMod le lf rq rf se sf sb mLean mRM mSurf).names := by
  simp only [splitMod, Module.names, linkProcs, splitStaticMods, List.cons_append,
    List.flatMap_cons, List.map_append, List.mem_append]
  exact Or.inl h

private theorem splitMod_meets_fits_bound {w : ℕ} {p : Program} {idx : String → ℕ}
    {le lf rq rf se sf sb : String}
    {σ Q θ_s : List ℕ → ℕ} {θ_lean : ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ}
    {d_s dFits_s dFits_l dFits_rm : ℕ}
    {T_sf T_sb : List ℕ → ℕ → ℕ} {T_fl : ℕ → ℕ → ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    (hσ10 : ∀ t, 10 ≤ σ t) (hQge : ∀ t, 3 * σ t + 5 ≤ Q t)
    (hSurf_poly : ∀ t N, θ_s t ≤ N →
      σ t ≤ (N + 2) ^ d_s ∧ Q t ≤ (N + 2) ^ d_s ∧ T_sb t N ≤ (N + 2) ^ d_s)
    (hdrv : (splitDriverMod le lf rq rf se sf sb).Placed p idx)
    (hsFits_m : Meets w p (idx ("surf:" ++ sf)) (surfaceFitsSpec w θ_s dFits_s T_sf))
    (hsBound_m : Meets w p (idx ("surf:" ++ sb)) (surfaceBoundSpec w σ Q T_sb))
    (hlFits_m : Meets w p (idx ("lean:" ++ lf)) (thresholdFitsSpec w θ_lean dFits_l T_fl))
    (hrmFits_m : Meets w p (idx ("rm:" ++ rf)) (thresholdFitsSpec2 w θ_rm dFits_rm T_frm)) :
    Meets w p (idx "splitFits") (splitFitsSpec w (splitThreshold σ Q θ_s θ_lean θ_rm)
      (splitFitsDegree d_s dFits_s dFits_l dFits_rm) (splitFitsCost σ Q θ_s T_sf T_sb T_fl T_frm)) ∧
    Meets w p (idx "splitBound") (splitBoundSpec w (splitROf σ Q) (splitBetaOf σ Q)
      (splitBoundCost Q T_sb)) := by
  constructor
  · have hfpow := forcingMulPow_meets (w := w)
      (hdrv.get (n := "forcingMulPow") (b := fun _ => forcingMulPow) (by simp [splitDriverMod]))
    have hcapF := cappedForcingBound_meets (w := w)
      (hdrv.get (n := "cappedForcingBound") (b := fun idx => cappedForcingBound (idx "forcingMulPow"))
        (by simp [splitDriverMod]))
      (hdrv.get (n := "forcingMulPow") (b := fun _ => forcingMulPow) (by simp [splitDriverMod]))
    have hchk := splitCheckParams_meets
      (hdrv.get (n := "splitCheckParams") (b := fun idx => splitCheckParams (idx "forcingMulPow")
        (idx "cappedForcingBound")) (by simp [splitDriverMod])) hfpow hcapF
    exact splitFits_meets hσ10 hQge hSurf_poly
      (hdrv.get (n := "splitFits") (b := fun idx => splitFits (idx ("surf:" ++ sf))
        (idx ("surf:" ++ sb)) (idx "splitCheckParams") (idx ("lean:" ++ lf))
        (idx ("rm:" ++ rf))) (by simp [splitDriverMod]))
      hsFits_m hsBound_m hchk hlFits_m hrmFits_m
  · have hpow := splitMulPow_meets (w := w)
      (hdrv.get (n := "splitMulPow") (b := fun _ => splitMulPow) (by simp [splitDriverMod]))
    have hforc := splitForcingBound_meets
      (hdrv.get (n := "splitForcingBound") (b := fun idx => splitForcingBound (idx "splitMulPow"))
        (by simp [splitDriverMod])) hpow
    exact splitBound_meets hσ10 hQge
      (hdrv.get (n := "splitBound") (b := fun idx => splitBound (idx ("surf:" ++ sb))
        (idx "splitForcingBound")) (by simp [splitDriverMod])) hsBound_m hforc

/-! ## 3. Main theorem: `splitContract_of_contracts` -/

private theorem splitContract_of_params
    (P : SplitBudgetParams)
    (hK_cent : P.K_cent = splitK_cent) (hK_tb : P.K_tb = splitK_tb)
    (hK_we : P.K_we = splitK_we) (hK_41 : P.K_41 = splitK_41)
    (hK_hc : P.K_hc = splitK_hc) (hK_51 : P.K_51 = splitK_51)
    {θ_lean : ℕ → ℕ} {d_l dFits_l dT_l : ℕ} {T_fl : ℕ → ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {d_rm dFits_rm dT_rm : ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    {θ_s : List ℕ → ℕ} {d_s dFits_s dT_s : ℕ} {T_sf : List ℕ → ℕ → ℕ}
    (hCl_comp : Computable P.C_lean) (hθl_comp : Computable θ_lean)
    (hTfl_al : AlmostLinear T_fl)
    (hTfl_poly : ∀ h N, T_fl h N ≤ fitsSpace dT_l h N)
    (hLean_poly : ∀ h N, 1 ≤ h → θ_lean h ≤ N →
      P.C_lean h * (N + 1) + P.C'_lean * (N + 1) ≤ (N + 2) ^ d_l)
    (hTrm_al : AlmostLinear P.T_rm) (hθrm_comp : Computable θ_rm)
    (hTfrm_al : AlmostLinear T_frm)
    (hTfrm_poly : ∀ a d N, T_frm (a, d) N ≤ fitsSpace2 dT_rm a d N)
    (hRM_poly : ∀ a d N, θ_rm (a, d) ≤ N → ∀ n ≤ N, P.T_rm (a, d) n ≤ (N + 2) ^ d_rm)
    (hσ_comp : Computable P.σ) (hQ_comp : Computable P.Q) (hθs_comp : Computable θ_s)
    (hTs_al : AlmostLinear P.T_s) (hTsf_al : AlmostLinear T_sf) (hTsb_al : AlmostLinear P.T_sb)
    (hTsf_poly : ∀ t N, T_sf t N ≤ fitsSpace dT_s t.length N)
    (hσ10 : ∀ t, 10 ≤ P.σ t) (hQge : ∀ t, 3 * P.σ t + 5 ≤ P.Q t)
    (hSurf_poly : ∀ t N, θ_s t ≤ N →
      P.σ t ≤ (N + 2) ^ d_s ∧ P.Q t ≤ (N + 2) ^ d_s ∧
      (∀ n ≤ N, P.T_s t n ≤ (N + 2) ^ d_s) ∧ (∀ n ≤ N, P.T_sb t n ≤ (N + 2) ^ d_s))
    {mLean mRM mSurf : Module String}
    {leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound : String}
    (hL_nr : mLean.NoRand) (hL_nd : mLean.names.Nodup)
    (hRM_nr : mRM.NoRand) (hRM_nd : mRM.names.Nodup)
    (hS_nr : mSurf.NoRand) (hS_nd : mSurf.names.Nodup)
    (hLean_meets : ∀ w p idx, mLean.Placed p idx →
      Meets w p (idx leanEntry) (leanSpec w P.C_lean P.C'_lean) ∧
      Meets w p (idx leanFits) (thresholdFitsSpec w θ_lean dFits_l T_fl))
    (hRM_meets : ∀ w p idx, mRM.Placed p idx →
      Meets w p (idx rmQuery) (rootedQuerySpec w P.T_rm) ∧
      Meets w p (idx rmFits) (thresholdFitsSpec2 w θ_rm dFits_rm T_frm))
    (hSurf_meets : ∀ w p idx, mSurf.Placed p idx →
      Meets w p (idx surfEntry) (surfaceSpec w P.Q P.σ P.T_s) ∧
      Meets w p (idx surfFits) (surfaceFitsSpec w θ_s dFits_s T_sf) ∧
      Meets w p (idx surfBound) (surfaceBoundSpec w P.σ P.Q P.T_sb)) :
    SplitContract := by
  refine ⟨splitROf P.σ P.Q, splitBetaOf P.σ P.Q, splitLinFactorOf P.σ P.Q,
    splitThreshold P.σ P.Q θ_s θ_lean θ_rm,
    splitContractDegree P.K_cent P.K_tb P.K_we P.K_41 P.K_hc P.K_51 d_s d_l d_rm,
    splitFitsDegree d_s dFits_s dFits_l dFits_rm,
    splitFitsTimeDegree d_s dT_s dT_l dT_rm,
    splitMainBudget P,
    splitFitsCost P.σ P.Q θ_s T_sf P.T_sb T_fl T_frm,
    splitBoundCost P.Q P.T_sb,
    computable_splitROf hσ_comp hQ_comp,
    computable_splitBetaOf hσ_comp hQ_comp,
    computable_splitLinFactorOf hσ_comp hQ_comp,
    computable_splitThreshold hσ_comp hQ_comp hθs_comp hθl_comp hθrm_comp,
    almostLinear_splitMainBudget P hσ_comp hQ_comp hCl_comp hTrm_al hTs_al hTsb_al,
    almostLinear_splitFitsCost hσ_comp hQ_comp hTsf_al hTsb_al hTfl_al hTfrm_al,
    almostLinear_splitBoundCost hQ_comp hTsb_al,
    splitFitsCost_le_fitsSpace hσ10 hQge (fun t N h => (hSurf_poly t N h).2.2.2 N le_rfl)
      hTsf_poly hTfl_poly hTfrm_poly,
    splitROf_pos P.σ P.Q,
    fun target N hthr =>
      splitContract_poly_bounds P hσ10 hQge hSurf_poly hLean_poly hRM_poly target N hthr,
    splitMod leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound mLean mRM mSurf,
    "splitMain", "splitFits", "splitBound",
    splitMod_noRand hL_nr hRM_nr hS_nr,
    splitMod_names_nodup hL_nd hRM_nd hS_nd,
    splitMod_mem_of_driver (by rw [splitDriverMod_names_eq]; decide),
    splitMod_mem_of_driver (by rw [splitDriverMod_names_eq]; decide),
    splitMod_mem_of_driver (by rw [splitDriverMod_names_eq]; decide),
    fun w p idx hpl => ?_⟩
  have hdrv : (splitDriverMod leanEntry leanFits rmQuery rmFits surfEntry surfFits surfBound).Placed p idx :=
    placed_mem_splitMod hpl (by simp [splitStaticMods])
  have hplL : mLean.Placed p (idx ∘ ("lean:" ++ ·)) :=
    placed_of_renameModule (placed_mem_splitMod hpl (by simp))
  have hplR : mRM.Placed p (idx ∘ ("rm:" ++ ·)) :=
    placed_of_renameModule (placed_mem_splitMod hpl (by simp))
  have hplS : mSurf.Placed p (idx ∘ ("surf:" ++ ·)) :=
    placed_of_renameModule (placed_mem_splitMod hpl (by simp))
  obtain ⟨hlEntry_m, hlFits_m⟩ := hLean_meets w p _ hplL
  obtain ⟨hrmQuery_m, hrmFits_m⟩ := hRM_meets w p _ hplR
  obtain ⟨hsEntry_m, hsFits_m, hsBound_m⟩ := hSurf_meets w p _ hplS
  have ⟨hfits_m, hbound_m⟩ := splitMod_meets_fits_bound hσ10 hQge
    (fun t N h => let ⟨a, b, _, d⟩ := hSurf_poly t N h; ⟨a, b, d N le_rfl⟩)
    hdrv hsFits_m hsBound_m hlFits_m hrmFits_m
  exact ⟨splitMod_meets_main hK_cent hK_tb hK_we hK_41 hK_hc hK_51 hσ10 hQge hpl
    hlEntry_m hrmQuery_m hsEntry_m hsBound_m, hfits_m, hbound_m⟩

/-- **Lemma 5.1 (`SplitContract`) from `LeanContract`, `RootedMinorContract`, and
`SurfaceContract`** (Section 2 module table, Section 5). -/
theorem splitContract_of_contracts
    (hLean : LeanContract)
    (hRM : RootedMinorContract)
    (hSurf : SurfaceContract) :
    SplitContract := by
  obtain ⟨C_lean, C'_lean, θ_lean, d_l, dFits_l, dT_l, T_fl,
    hCl_comp, hθl_comp, hTfl_al, hTfl_poly, hLean_poly,
    mLean, leanEntry, leanFits, hL_nr, hL_nd, _, _, hLean_meets⟩ := hLean
  obtain ⟨T_rm, m_rm, T_m_rm, θ_rm, d_rm, dFits_rm, dT_rm, T_frm,
    hTrm_al, _, _, hθrm_comp, hTfrm_al, hTfrm_poly, hRM_poly,
    mRM, _, rmQuery, _, _, rmFits, hRM_nr, hRM_nd, _, _, _, _, _, hRM_meets⟩ := hRM
  obtain ⟨σ, Q, θ_s, d_s, dFits_s, dT_s, T_s, T_sf, T_sb,
    hσ_comp, hQ_comp, hθs_comp, hTs_al, hTsf_al, hTsb_al, hTsf_poly,
    hσ10, hQge, hSurf_poly,
    mSurf, surfEntry, surfFits, surfBound, hS_nr, hS_nd, _, _, _, hSurf_meets⟩ := hSurf
  let P : SplitBudgetParams :=
    { K_cent := splitK_cent, K_tb := splitK_tb, K_we := splitK_we,
      K_41 := splitK_41, K_hc := splitK_hc, K_51 := splitK_51,
      σ := σ, Q := Q, C_lean := C_lean, C'_lean := C'_lean,
      T_rm := T_rm, T_s := T_s, T_sb := T_sb }
  exact splitContract_of_params P rfl rfl rfl rfl rfl rfl
    hCl_comp hθl_comp hTfl_al hTfl_poly hLean_poly
    hTrm_al hθrm_comp hTfrm_al hTfrm_poly (fun a d N h => (hRM_poly a d N h).1)
    hσ_comp hQ_comp hθs_comp hTs_al hTsf_al hTsb_al hTsf_poly hσ10 hQge hSurf_poly
    hL_nr hL_nd hRM_nr hRM_nd hS_nr hS_nd hLean_meets
    (fun w p idx h => let ⟨_, a, _, _, b⟩ := hRM_meets w p idx h; ⟨a, b⟩) hSurf_meets

end MinorDecomp
