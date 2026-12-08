module

public import MinorDecomp.Wall.Lemma131ModuleStages
public import MinorDecomp.Wall.Lemma131ModuleStages4
public import MinorDecomp.Wall.Lemma131AlgoS4C
public import MinorDecomp.Wall.Claim13AAlgo
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The module of the program of Lemma 13.1

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
in one module: its top (`l131TopMain`, `l131TopFin`, `l131TopRest`, `l131TopTail`), the modules of
its parts (`Lemma131ModuleStages.lean`, `Lemma131ModuleStages4.lean`), and Claim 13.A from
`claim13A_algo` with the prefix `"c1ca."`. Stage 4C meets `l131Stage4CSpec`, and the top calls it
through `l131S4CSpec`, which follows by `l131S4C_meets_of_stage4C`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- The four procedures of the top of the program, with names `"c1top.*"`. They call the entries
of the modules of the parts. -/
def l131TopTopMod : Module String :=
  ⟨[("c1top.l131TopTail", fun idx => l131TopTail (idx "c1s3b.l131Stage3B") (idx "c1s4a.l131Stage4A")
      (idx "c1s4b.l131Stage4B") (idx "c1s4c.l131Stage4C")),
    ("c1top.l131TopRest", fun idx => l131TopRest (idx "c1s2.l131Stage2") (idx "c1s3a.l131Stage3A")
      (idx "c1top.l131TopTail")),
    ("c1top.l131TopFin", fun idx => l131TopFin (idx "c1top.l131TopRest")),
    ("c1top.l131TopMain", fun idx => l131TopMain (idx "c1sl.l131SliceWallToQ")
      (idx "c1rc.l131Phase1RunCA") (idx "c1top.l131TopFin"))]⟩

/-- The procedures of the program of Lemma 13.1, without Claim 13.A. -/
def l131OwnMod (caEntry : String) : Module String :=
  ⟨l131TopTopMod.procs ++ l131SliceMod.procs ++ (l131RunCAMod caEntry).procs ++ l131S2Mod.procs ++
    l131S3AMod.procs ++ l131S3BMod.procs ++ l131S4AMod.procs ++ l131S4BMod.procs ++ l131S4CMod.procs⟩

/-- The names of `l131OwnMod`. -/
def l131OwnNames : List String :=
  ["c1top.l131TopTail", "c1top.l131TopRest", "c1top.l131TopFin", "c1top.l131TopMain", "c1sl.l131SliceAlloc",
   "c1sl.l131FillSliceH", "c1sl.copySlice", "c1sl.sliceGridCsr", "c1sl.sliceWallBt",
   "c1sl.sliceWallHoriz", "c1sl.l131SliceH", "c1sl.sliceWallVert", "c1sl.l131SliceV",
   "c1sl.l131SliceWallToQ", "c1rc.l131FillCADescHead", "c1rc.l131FillCADescTail", "c1rc.claim13AFromDesc",
   "c1rc.l131Phase1RunCA", "c1s2.l131BuildWallDesc", "c1s2.l131FillP2Meta", "c1s2.l131Phase2PrepAlloc",
   "c1s2.markSliceVal", "c1s2.buildDelEdgeToG", "c1s2.buildCompEdgeMaps", "c1s2.prepCompassEdges",
   "c1s2.l131Phase2PrepEdges", "c1s2.unpackMapTables", "c1s2.l131Phase2PrepMap", "c1s2.l131FillP2Rec",
   "c1s2.l131RunPhase2A", "c1s2.l131Stage2A", "c1s2.l131Phase2RefineAlloc", "c1s2.copyRelabelSlice",
   "c1s2.unpackCellRelField", "c1s2.copyMarkCellEdges", "c1s2.unpackCellEdgeField",
   "c1s2.unpackOneCell", "c1s2.unpackCells", "c1s2.readCoreEdge", "c1s2.readCoreFromDesc",
   "c1s2.l131Phase2UnpackCore", "c1s2.l131WriteTracedDesc", "c1s2.writeQuad", "c1s2.addMapEdge",
   "c1s2.refineCell3", "c1s2.refineOneCell", "c1s2.refineOrdCells", "c1s2.l131Phase2RunRefine",
   "c1s2.l131RunPhase2B", "c1s2.l131Stage2B", "c1s2.l131Stage2", "c1s3a.l131Phase3TraceAllocA",
   "c1s3a.emitLayerRunH", "c1s3a.emitLayerRunV", "c1s3a.emitLayerCoords", "c1s3a.appendOrientedSeg",
   "c1s3a.appendHorizEdge", "c1s3a.appendVertEdge", "c1s3a.appendWallCoordEdge",
   "c1s3a.traceWallCoordCycle", "c1s3a.traceFromWallDesc", "c1s3a.collectNodePositions",
   "c1s3a.lookupChord", "c1s3a.traceGroundedStep", "c1s3a.traceGroundedCycle",
   "c1s3a.traceGndFromDesc", "c1s3a.zeroArr", "c1s3a.zeroFour", "c1s3a.traceBoundaryTrack",
   "c1s3a.l131Phase3TraceTracks", "c1s3a.l131RunPhase3Trace", "c1s3a.l131PeelBufAlloc",
   "c1s3a.l131FillPeelHead", "c1s3a.l131FillPeelTailRec", "c1s3a.markCycleFlags",
   "c1s3a.traceRelaxFlag", "c1s3a.traceSideScan", "c1s3a.alignCycleBySideAlgo", "c1s3a.peelMapScan",
   "c1s3a.collectKeptFlags", "c1s3a.copyPeeledTables", "c1s3a.rewirePeelT1", "c1s3a.peelMapBuild",
   "c1s3a.peelMapSide", "c1s3a.peelFromDesc", "c1s3a.l131PeelRunWithFaces", "c1s3a.l131RunPhase3Peel1",
   "c1s3a.l131Stage3A", "c1s3b.l131CalcCapR", "c1s3b.l131FillSphA1", "c1s3b.l131FillSphA2",
   "c1s3b.l131Phase3SphPEAlloc", "c1s3b.mapLookupArray", "c1s3b.filterCellsAndFaces",
   "c1s3b.spherePostPeel", "c1s3b.l131Phase3SphPost", "c1s3b.markMappedSliceVal",
   "c1s3b.markCellsMappedVal", "c1s3b.countBuckets", "c1s3b.prefixSumBuckets",
   "c1s3b.scatterBuckets", "c1s3b.bucketByOwner", "c1s3b.collectCenterEdges",
   "c1s3b.sphereEdgesPhase", "c1s3b.l131Phase3SphEdges", "c1s3b.l131RunPhase3SphPE", "c1s3b.l131FillSphV",
   "c1s3b.markSliceVal", "c1s3b.markCellsVal", "c1s3b.sphereMarkVerts", "c1s3b.collectCenterVerts",
   "c1s3b.l131Phase3SphVerts", "c1s3b.l131RunPhase3SphV", "c1s3b.l131FillSphMC", "c1s3b.l131FillSphOrd",
   "c1s3b.emitNodeMap", "c1s3b.emitSlice", "c1s3b.emitCell", "c1s3b.sphereEmitHead",
   "c1s3b.emitSphOrdCells", "c1s3b.l131Phase3SphEmit", "c1s3b.l131RunPhase3SphEmit",
   "c1s3b.l131Stage3BHi", "c1s3b.l131Stage3B", "c1s4a.l131PeelBufAlloc", "c1s4a.l131FillPeelHead",
   "c1s4a.l131FillPeelTailRec", "c1s4a.markCycleFlags", "c1s4a.traceRelaxFlag", "c1s4a.traceSideScan",
   "c1s4a.alignCycleBySideAlgo", "c1s4a.peelMapScan", "c1s4a.collectKeptFlags",
   "c1s4a.copyPeeledTables", "c1s4a.rewirePeelT1", "c1s4a.peelMapBuild", "c1s4a.peelMapSide",
   "c1s4a.peelFromDesc", "c1s4a.l131PeelRunWithFaces", "c1s4a.l131RunPhase4Peel2",
   "c1s4a.l131FillWorkPostA", "c1s4a.l131Phase4PostAlloc", "c1s4a.mapLookupArray", "c1s4a.markSliceVal",
   "c1s4a.filterSubCellsAndFaces", "c1s4a.workPostPeel", "c1s4a.l131Phase4WorkPost",
   "c1s4a.l131RunPhase4Post", "c1s4a.l131FillWorkVertsA", "c1s4a.markCellsVal", "c1s4a.workMarkVerts",
   "c1s4a.collectWorkVerts", "c1s4a.l131Phase4WorkVerts", "c1s4a.l131RunPhase4Verts",
   "c1s4a.l131Stage4AHi", "c1s4a.l131Stage4A", "c1s4b.l131CalcCapR", "c1s4b.l131FillWorkEdgesA",
   "c1s4b.l131Phase4WorkEdgesAlloc", "c1s4b.markSliceVal", "c1s4b.markMappedSliceVal",
   "c1s4b.markCellsMappedVal", "c1s4b.workMarkEdges", "c1s4b.collectWorkEdges",
   "c1s4b.countBuckets", "c1s4b.prefixSumBuckets", "c1s4b.scatterBuckets", "c1s4b.bucketByOwner",
   "c1s4b.workCollectBucketEdges", "c1s4b.l131Phase4WorkEdges", "c1s4b.l131RunPhase4Edges",
   "c1s4b.l131FillEmitSocA", "c1s4b.emitRelabelSlice", "c1s4b.emitWorkSociety",
   "c1s4b.l131Phase4EmitSoc", "c1s4b.l131RunPhase4Soc", "c1s4b.l131FillWorkRendMC",
   "c1s4b.l131FillWorkRendOrd", "c1s4b.emitNodeMapRelabel", "c1s4b.emitSlice",
   "c1s4b.emitCellRelabel", "c1s4b.workEmitRendHead", "c1s4b.emitWorkOrdCells",
   "c1s4b.l131Phase4WorkRendTail", "c1s4b.l131Phase4WorkRend", "c1s4b.l131RunPhase4Rend",
   "c1s4b.l131Stage4BHi", "c1s4b.l131Stage4B", "c1s4c.l131CalcCapCP", "c1s4c.l131FillRadRowsA",
   "c1s4c.emitLayerRunH", "c1s4c.emitLayerRunV", "c1s4c.emitLayerCoords", "c1s4c.appendOrientedSeg",
   "c1s4c.appendHorizEdge", "c1s4c.appendVertEdge", "c1s4c.appendWallCoordEdge",
   "c1s4c.traceWallCoordCycle", "c1s4c.traceFromWallDesc", "c1s4c.emitRelabelSlice",
   "c1s4c.emitSlice", "c1s4c.emitRelabCycle", "c1s4c.zeroArr", "c1s4c.zeroFour",
   "c1s4c.liftOneRing", "c1s4c.liftAllRings", "c1s4c.l131Phase4Rings", "c1s4c.fillIdArr",
   "c1s4c.readRowLeft", "c1s4c.readRowFromDesc", "c1s4c.findLastHit", "c1s4c.findFirstHit",
   "c1s4c.trimRemapRow", "c1s4c.buildOneRadial", "c1s4c.buildAllRadials", "c1s4c.emitMarkedRows",
   "c1s4c.l131Phase4RadialsRows", "c1s4c.l131RunPhase4RingsRad", "c1s4c.l131WriteHeaderA",
   "c1s4c.l131WriteHeaderB", "c1s4c.l131Stage4CHi", "c1s4c.l131Stage4C"]

end

public theorem l131TopTopMod_noRand : l131TopTopMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem l131OwnMod_noRand (caEntry : String) : (l131OwnMod caEntry).NoRand := by
  intro q hq idx
  simp only [l131OwnMod, List.mem_append] at hq
  rcases hq with (((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq
  · exact l131TopTopMod_noRand q hq idx
  · exact l131SliceMod_noRand q hq idx
  · exact l131RunCAMod_noRand caEntry q hq idx
  · exact l131S2Mod_noRand q hq idx
  · exact l131S3AMod_noRand q hq idx
  · exact l131S3BMod_noRand q hq idx
  · exact l131S4AMod_noRand q hq idx
  · exact l131S4BMod_noRand q hq idx
  · exact l131S4CMod_noRand q hq idx

set_option maxRecDepth 8000 in
public theorem l131OwnMod_names (caEntry : String) : (l131OwnMod caEntry).names = l131OwnNames := rfl

set_option maxRecDepth 8000 in
private theorem l131OwnNames_nodup_and_not_ca :
    l131OwnNames.Nodup ∧
    ∀ y ∈ l131OwnNames, ∀ s, y ≠ "c1ca." ++ s := by
  refine ⟨by fast_names_nodup, by fast_names_no_prefix⟩

set_option maxHeartbeats 2000000 in
/-- The entry `"c1top.l131TopMain"` of `l131OwnMod` meets `l131TopSpec`, given Claim 13.A at
`"c1ca." ++ caEntry`, when `16 < 2 ^ w`. -/
public theorem l131OwnMod_meets {w C_disk : ℕ} {p : Program} {idx : String → ℕ}
    {caEntry : String} (hw16 : 16 < 2 ^ w) (hpl : (l131OwnMod caEntry).Placed p idx)
    (hCA : Meets w p (idx ("c1ca." ++ caEntry)) (claim13ASpec w C_disk)) :
    Meets w p (idx "c1top.l131TopMain") (l131TopSpec w C_disk) := by
  have hpT : l131TopTopMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpSl : l131SliceMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpRC : (l131RunCAMod caEntry).Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpS2 : l131S2Mod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpS3A : l131S3AMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpS3B : l131S3BMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpS4A : l131S4AMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpS4B : l131S4BMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hpS4C : l131S4CMod.Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [l131OwnMod, hq])
  have hTail := l131TopTail_meets (w := w) (hpT.get (n := "c1top.l131TopTail")
    (b := fun idx => l131TopTail (idx "c1s3b.l131Stage3B") (idx "c1s4a.l131Stage4A")
      (idx "c1s4b.l131Stage4B") (idx "c1s4c.l131Stage4C")) (by first | mem_step | simp [l131TopTopMod]))
    (l131S3BMod_meets hw16 hpS3B) (l131S4AMod_meets hw16 hpS4A) (l131S4BMod_meets hw16 hpS4B)
    (l131S4C_meets_of_stage4C (l131S4CMod_meets hw16 hpS4C))
  have hRest := l131TopRest_meets (w := w) (hpT.get (n := "c1top.l131TopRest")
    (b := fun idx => l131TopRest (idx "c1s2.l131Stage2") (idx "c1s3a.l131Stage3A")
      (idx "c1top.l131TopTail")) (by first | mem_step | simp [l131TopTopMod]))
    (l131S2Mod_meets hw16 hpS2) (l131S3AMod_meets hw16 hpS3A) hTail
  have hFin := l131TopFin_meets (w := w) (C_disk := C_disk) (hpT.get (n := "c1top.l131TopFin")
    (b := fun idx => l131TopFin (idx "c1top.l131TopRest")) (by first | mem_step | simp [l131TopTopMod])) hRest
  exact l131TopMain_meets (w := w) (hpT.get (n := "c1top.l131TopMain")
    (b := fun idx => l131TopMain (idx "c1sl.l131SliceWallToQ") (idx "c1rc.l131Phase1RunCA")
      (idx "c1top.l131TopFin")) (by first | mem_step | simp [l131TopTopMod]))
    (l131SliceMod_meets hw16 hpSl) (l131RunCAMod_meets hw16 hpRC hCA) hFin

/-- **The program of Lemma 13.1 (`lem:wall-state`, Section 13), as one module.**
Given `DiskContract` (for Claim 13.A), there are a constant `C_disk` and one deterministic module
`m` whose entry meets `l131TopSpec w C_disk` at every word size `w`. -/
public theorem l131Top_algo (hDisk : DiskContract) :
    ∃ (C_disk : ℕ) (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (l131TopSpec w C_disk) := by
  obtain ⟨C_disk, mCA, eCA, hCANoRand, hCANodup, -, hCAMeets⟩ := claim13A_algo hDisk
  let mCA' := renameModule (fun s => "c1ca." ++ s) mCA
  let mAll : Module String := ⟨(l131OwnMod eCA).procs ++ mCA'.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append] at hq
    rcases hq with hq | hq
    · exact l131OwnMod_noRand eCA q hq idx
    · exact renameModule_noRand _ hCANoRand q hq idx
  have hnames : mAll.names = l131OwnNames ++ mCA'.names := by
    rw [← l131OwnMod_names eCA]
    simp [mAll, Module.names, List.map_append]
  have hInjCA : Function.Injective (fun s : String => "c1ca." ++ s) :=
    fun a b h => by simpa using h
  have hNodup : mAll.names.Nodup := by
    rw [hnames, List.nodup_append]
    refine ⟨l131OwnNames_nodup_and_not_ca.1, renameModule_names_nodup hInjCA hCANodup, ?_⟩
    intro a ha b hb hab
    rw [renameModule_names, List.mem_map] at hb
    obtain ⟨s, -, rfl⟩ := hb
    exact l131OwnNames_nodup_and_not_ca.2 a ha s hab
  refine ⟨C_disk, mAll, "c1top.l131TopMain", hNoRand, hNodup,
    by simp [mAll, l131OwnMod, l131TopTopMod, Module.names], ?_⟩
  intro w p idx hpl
  have hpOwn : (l131OwnMod eCA).Placed p idx := fun n b hq => hpl n b (by simp [mAll, hq])
  by_cases hw16 : 16 < 2 ^ w
  · have hpCA' : mCA'.Placed p idx := fun n b hq => hpl n b (by simp [mAll, hq])
    exact l131OwnMod_meets hw16 hpOwn (hCAMeets w p _ (placed_of_renameModule hpCA'))
  · have hproc := hpOwn.get (n := "c1top.l131TopMain")
      (b := fun idx => l131TopMain (idx "c1sl.l131SliceWallToQ") (idx "c1rc.l131Phase1RunCA")
        (idx "c1top.l131TopFin")) (by first | mem_step | simp [l131OwnMod, l131TopTopMod])
    sep_enter x with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB _
    have h1000 : 1000 ≤ lemma131Budget C_disk x.p x.σ x.G := by
      unfold lemma131Budget lemma131BudgetNM; wr_omega
    wr_omega

end MinorDecomp.Wall
