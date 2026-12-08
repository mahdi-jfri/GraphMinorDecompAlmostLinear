module

public import MinorDecomp.Wall.Lemma131Algo
public import WordRAM.Module
public import MinorDecomp.Nest.ScanAlgo
public import MinorDecomp.Wall.Lemma131Bucket
public import MinorDecomp.Wall.Lemma131EmitEncode
public import MinorDecomp.Wall.Lemma131Exec3BMath
public import MinorDecomp.Wall.Lemma131Exec4A
public import MinorDecomp.Wall.Lemma131Exec4B
public import MinorDecomp.Wall.Lemma131Exec4C
public import MinorDecomp.Wall.Lemma131Marks
public import MinorDecomp.Wall.Lemma131PeelAlgo
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Wall.Lemma131Phase3Trace
public import MinorDecomp.Wall.Lemma131Phase4A
public import MinorDecomp.Wall.Lemma131Phase4B
public import MinorDecomp.Wall.Lemma131RadialsAlgo
public import MinorDecomp.Wall.Lemma131RingsAlgo
public import MinorDecomp.Wall.Lemma131RunPhase4A
public import MinorDecomp.Wall.Lemma131RunPhase4B
public import MinorDecomp.Wall.Lemma131RunPhase4C
public import MinorDecomp.Wall.Lemma131SphereDriver
public import MinorDecomp.Wall.Lemma131WallCycles
public import MinorDecomp.Wall.Lemma131WallRadial
public import MinorDecomp.Wall.Lemma131WallRead
public import MinorDecomp.Wall.Lemma131WorkAlgo
public import MinorDecomp.Wall.Lemma131WorkDriver
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The modules of stages 4A, 4B and 4C of Lemma 13.1

This file continues `Lemma131ModuleStages.lean` with the last three parts of the program of
Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): stages 4A, 4B and 4C. The
procedures of each stage are in one module, with its own prefix for the names (`"c1s4a."`,
`"c1s4b."`, `"c1s4c."`). For each stage, `*_meets` proves that its entry meets its spec in every
program that places the module, when `16 < 2 ^ w`. The proofs only compose the `*_meets`
theorems of the procedures.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- The procedures of stage 4A (`l131Stage4A`), with names `"c1s4a.*"`. -/
def l131S4AMod : Module String :=
  ⟨[("c1s4a.l131PeelBufAlloc", fun _ => l131PeelBufAlloc),
    ("c1s4a.l131FillPeelHead", fun _ => l131FillPeelHead),
    ("c1s4a.l131FillPeelTailRec", fun _ => l131FillPeelTailRec),
    ("c1s4a.markCycleFlags", fun _ => markCycleFlags),
    ("c1s4a.traceRelaxFlag", fun _ => traceRelaxFlag),
    ("c1s4a.traceSideScan", fun idx => traceSideScan (idx "c1s4a.traceRelaxFlag")),
    ("c1s4a.alignCycleBySideAlgo", fun _ => alignCycleBySideAlgo),
    ("c1s4a.peelMapScan", fun idx => peelMapScan (idx "c1s4a.markCycleFlags")
      (idx "c1s4a.traceSideScan") (idx "c1s4a.alignCycleBySideAlgo")),
    ("c1s4a.collectKeptFlags", fun _ => collectKeptFlags),
    ("c1s4a.copyPeeledTables", fun _ => copyPeeledTables),
    ("c1s4a.rewirePeelT1", fun _ => rewirePeelT1),
    ("c1s4a.peelMapBuild", fun idx => peelMapBuild (idx "c1s4a.collectKeptFlags")
      (idx "c1s4a.copyPeeledTables") (idx "c1s4a.rewirePeelT1")),
    ("c1s4a.peelMapSide", fun idx => peelMapSide (idx "c1s4a.peelMapScan")
      (idx "c1s4a.peelMapBuild")),
    ("c1s4a.peelFromDesc", fun idx => peelFromDesc (idx "c1s4a.peelMapSide")),
    ("c1s4a.l131PeelRunWithFaces", fun idx => l131PeelRunWithFaces (idx "c1s4a.l131FillPeelHead")
      (idx "c1s4a.l131FillPeelTailRec") (idx "c1s4a.peelFromDesc")),
    ("c1s4a.l131RunPhase4Peel2", fun idx => l131RunPhase4Peel2 (idx "c1s4a.l131PeelBufAlloc")
      (idx "c1s4a.l131PeelRunWithFaces")),
    ("c1s4a.l131FillWorkPostA", fun _ => l131FillWorkPostA),
    ("c1s4a.l131Phase4PostAlloc", fun _ => l131Phase4PostAlloc),
    ("c1s4a.mapLookupArray", fun _ => mapLookupArray),
    ("c1s4a.markSliceVal", fun _ => markSliceVal),
    ("c1s4a.filterSubCellsAndFaces", fun _ => filterSubCellsAndFaces),
    ("c1s4a.workPostPeel", fun idx => workPostPeel (idx "c1s4a.mapLookupArray")
      (idx "c1s4a.markSliceVal") (idx "c1s4a.filterSubCellsAndFaces")),
    ("c1s4a.l131Phase4WorkPost", fun idx => l131Phase4WorkPost (idx "c1s4a.workPostPeel")),
    ("c1s4a.l131RunPhase4Post", fun idx => l131RunPhase4Post (idx "c1s4a.l131FillWorkPostA")
      (idx "c1s4a.l131Phase4PostAlloc") (idx "c1s4a.l131Phase4WorkPost")),
    ("c1s4a.l131FillWorkVertsA", fun _ => l131FillWorkVertsA),
    ("c1s4a.markCellsVal", fun idx => markCellsVal (idx "c1s4a.markSliceVal")),
    ("c1s4a.workMarkVerts", fun idx => workMarkVerts (idx "c1s4a.markSliceVal")
      (idx "c1s4a.markCellsVal")),
    ("c1s4a.collectWorkVerts", fun _ => collectWorkVerts),
    ("c1s4a.l131Phase4WorkVerts", fun idx => l131Phase4WorkVerts (idx "c1s4a.workMarkVerts")
      (idx "c1s4a.collectWorkVerts")),
    ("c1s4a.l131RunPhase4Verts", fun idx => l131RunPhase4Verts (idx "c1s4a.l131FillWorkVertsA")
      (idx "c1s4a.l131Phase4WorkVerts")),
    ("c1s4a.l131Stage4AHi", fun idx => l131Stage4AHi (idx "c1s4a.l131RunPhase4Post")
      (idx "c1s4a.l131RunPhase4Verts")),
    ("c1s4a.l131Stage4A", fun idx => l131Stage4A (idx "c1s4a.l131RunPhase4Peel2")
      (idx "c1s4a.l131Stage4AHi"))]⟩

public theorem l131S4AMod_noRand : l131S4AMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1s4a.l131Stage4A"` of `l131S4AMod` meets the spec of `l131Stage4A`. -/
public theorem l131S4AMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131S4AMod.Placed p idx) :
    Meets w p (idx "c1s4a.l131Stage4A") ((l131Stage4ASpec w).withCost fun x _ =>
      let s := x.s; let u := s.u; let o := s.o
      l131Stage4ACost o.M_sph.F o.Γ_w.length o.keptSphIdxs.length
        o.M_sph.F u.G.n o.keptSphIdxs.length
        (start (fun i => (u.R0.cells.getD i emptyCell).verts) u.s₀.R.cells.length) u.G.n) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have m_l131PeelBufAlloc := l131PeelBufAlloc_meets (w := w)
      (hpl.get (n := "c1s4a.l131PeelBufAlloc") (b := fun _ => l131PeelBufAlloc) (by first | mem_step | simp [l131S4AMod]))
  have m_l131FillPeelHead := l131FillPeelHead_meets (w := w)
      (hpl.get (n := "c1s4a.l131FillPeelHead") (b := fun _ => l131FillPeelHead) (by first | mem_step | simp [l131S4AMod]))
  have m_l131FillPeelTailRec := l131FillPeelTailRec_meets (w := w) (hpl.get
      (n := "c1s4a.l131FillPeelTailRec") (b := fun _ => l131FillPeelTailRec) (by first | mem_step | simp [l131S4AMod]))
  have m_markCycleFlags := markCycleFlags_meets (w := w) hw2
      (hpl.get (n := "c1s4a.markCycleFlags") (b := fun _ => markCycleFlags) (by first | mem_step | simp [l131S4AMod]))
  have m_traceRelaxFlag := traceRelaxFlag_meets (w := w) hw1
      (hpl.get (n := "c1s4a.traceRelaxFlag") (b := fun _ => traceRelaxFlag) (by first | mem_step | simp [l131S4AMod]))
  have m_traceSideScan := traceSideScan_meets (w := w) hw1 (hpl.get (n := "c1s4a.traceSideScan")
      (b := fun idx => traceSideScan (idx "c1s4a.traceRelaxFlag")) (by first | mem_step | simp [l131S4AMod]))
      m_traceRelaxFlag
  have m_alignCycleBySideAlgo := alignCycleBySide_meets (w := w) hw2 (hpl.get
      (n := "c1s4a.alignCycleBySideAlgo") (b := fun _ => alignCycleBySideAlgo) (by first | mem_step | simp [l131S4AMod]))
  have m_peelMapScan := peelMapScan_meets (w := w) (hpl.get (n := "c1s4a.peelMapScan") (b := fun idx
      => peelMapScan (idx "c1s4a.markCycleFlags") (idx "c1s4a.traceSideScan")
      (idx "c1s4a.alignCycleBySideAlgo")) (by first | mem_step | simp [l131S4AMod])) m_markCycleFlags m_traceSideScan
      m_alignCycleBySideAlgo
  have m_collectKeptFlags := collectKeptFlags_meets (w := w) hw2 (hpl.get
      (n := "c1s4a.collectKeptFlags") (b := fun _ => collectKeptFlags) (by first | mem_step | simp [l131S4AMod]))
  have m_copyPeeledTables := copyPeeledTables_meets (w := w) hw1 (hpl.get
      (n := "c1s4a.copyPeeledTables") (b := fun _ => copyPeeledTables) (by first | mem_step | simp [l131S4AMod]))
  have m_rewirePeelT1 := rewirePeelT1_meets (w := w) hw1
      (hpl.get (n := "c1s4a.rewirePeelT1") (b := fun _ => rewirePeelT1) (by first | mem_step | simp [l131S4AMod]))
  have m_peelMapBuild := peelMapBuild_meets (w := w) hw2 (hpl.get (n := "c1s4a.peelMapBuild") (b :=
      fun idx => peelMapBuild (idx "c1s4a.collectKeptFlags") (idx "c1s4a.copyPeeledTables")
      (idx "c1s4a.rewirePeelT1")) (by first | mem_step | simp [l131S4AMod])) m_collectKeptFlags m_copyPeeledTables
      m_rewirePeelT1
  have m_peelMapSide := peelMapSide_meets (w := w) (hpl.get (n := "c1s4a.peelMapSide")
      (b := fun idx => peelMapSide (idx "c1s4a.peelMapScan") (idx "c1s4a.peelMapBuild"))
      (by first | mem_step | simp [l131S4AMod])) m_peelMapScan m_peelMapBuild
  have m_peelFromDesc := peelFromDesc_meets (w := w) (hpl.get (n := "c1s4a.peelFromDesc")
      (b := fun idx => peelFromDesc (idx "c1s4a.peelMapSide")) (by first | mem_step | simp [l131S4AMod])) m_peelMapSide
  have m_l131PeelRunWithFaces := l131PeelRunWithFaces_meets (w := w) (hpl.get
      (n := "c1s4a.l131PeelRunWithFaces") (b := fun idx => l131PeelRunWithFaces
      (idx "c1s4a.l131FillPeelHead") (idx "c1s4a.l131FillPeelTailRec") (idx "c1s4a.peelFromDesc"))
      (by first | mem_step | simp [l131S4AMod])) m_l131FillPeelHead m_l131FillPeelTailRec m_peelFromDesc
  have m_l131RunPhase4Peel2 := l131RunPhase4Peel2_meets (w := w) (hpl.get
      (n := "c1s4a.l131RunPhase4Peel2") (b := fun idx => l131RunPhase4Peel2 (idx "c1s4a.l131PeelBufAlloc")
      (idx "c1s4a.l131PeelRunWithFaces")) (by first | mem_step | simp [l131S4AMod])) m_l131PeelBufAlloc m_l131PeelRunWithFaces
  have m_l131FillWorkPostA := l131FillWorkPostA_meets (w := w)
      (hpl.get (n := "c1s4a.l131FillWorkPostA") (b := fun _ => l131FillWorkPostA) (by first | mem_step | simp [l131S4AMod]))
  have m_l131Phase4PostAlloc := l131Phase4PostAlloc_meets (w := w) (hpl.get
      (n := "c1s4a.l131Phase4PostAlloc") (b := fun _ => l131Phase4PostAlloc) (by first | mem_step | simp [l131S4AMod]))
  have m_mapLookupArray := mapLookupArray_meets (w := w) hw1
      (hpl.get (n := "c1s4a.mapLookupArray") (b := fun _ => mapLookupArray) (by first | mem_step | simp [l131S4AMod]))
  have m_markSliceVal := markSliceVal_meets (w := w) hw1
      (hpl.get (n := "c1s4a.markSliceVal") (b := fun _ => markSliceVal) (by first | mem_step | simp [l131S4AMod]))
  have m_filterSubCellsAndFaces := filterSubCellsAndFaces_meets (w := w) hw2 (hpl.get
      (n := "c1s4a.filterSubCellsAndFaces") (b := fun _ => filterSubCellsAndFaces)
      (by first | mem_step | simp [l131S4AMod]))
  have m_workPostPeel := workPostPeel_meets (w := w) (hpl.get (n := "c1s4a.workPostPeel") (b := fun
      idx => workPostPeel (idx "c1s4a.mapLookupArray") (idx "c1s4a.markSliceVal")
      (idx "c1s4a.filterSubCellsAndFaces")) (by first | mem_step | simp [l131S4AMod])) m_mapLookupArray m_markSliceVal
      m_filterSubCellsAndFaces
  have m_l131Phase4WorkPost := l131Phase4WorkPost_meets (w := w) (hpl.get
      (n := "c1s4a.l131Phase4WorkPost") (b := fun idx => l131Phase4WorkPost (idx "c1s4a.workPostPeel"))
      (by first | mem_step | simp [l131S4AMod])) m_workPostPeel
  have m_l131RunPhase4Post := l131RunPhase4Post_meets (w := w) (hpl.get (n := "c1s4a.l131RunPhase4Post")
      (b := fun idx => l131RunPhase4Post (idx "c1s4a.l131FillWorkPostA") (idx "c1s4a.l131Phase4PostAlloc")
      (idx "c1s4a.l131Phase4WorkPost")) (by first | mem_step | simp [l131S4AMod])) m_l131FillWorkPostA m_l131Phase4PostAlloc
      m_l131Phase4WorkPost
  have m_l131FillWorkVertsA := l131FillWorkVertsA_meets (w := w) (hpl.get
      (n := "c1s4a.l131FillWorkVertsA") (b := fun _ => l131FillWorkVertsA) (by first | mem_step | simp [l131S4AMod]))
  have m_markCellsVal := markCellsVal_meets (w := w) hw2 (hpl.get (n := "c1s4a.markCellsVal")
      (b := fun idx => markCellsVal (idx "c1s4a.markSliceVal")) (by first | mem_step | simp [l131S4AMod])) m_markSliceVal
  have m_workMarkVerts := workMarkVerts_meets (w := w) (hpl.get (n := "c1s4a.workMarkVerts")
      (b := fun idx => workMarkVerts (idx "c1s4a.markSliceVal") (idx "c1s4a.markCellsVal"))
      (by first | mem_step | simp [l131S4AMod])) m_markSliceVal m_markCellsVal
  have m_collectWorkVerts := collectWorkVerts_meets (w := w) hw1 (hpl.get
      (n := "c1s4a.collectWorkVerts") (b := fun _ => collectWorkVerts) (by first | mem_step | simp [l131S4AMod]))
  have m_l131Phase4WorkVerts := l131Phase4WorkVerts_meets (w := w) (hpl.get
      (n := "c1s4a.l131Phase4WorkVerts")
      (b := fun idx => l131Phase4WorkVerts (idx "c1s4a.workMarkVerts") (idx "c1s4a.collectWorkVerts"))
      (by first | mem_step | simp [l131S4AMod])) m_workMarkVerts m_collectWorkVerts
  have m_l131RunPhase4Verts := l131RunPhase4Verts_meets (w := w) (hpl.get
      (n := "c1s4a.l131RunPhase4Verts") (b := fun idx => l131RunPhase4Verts
      (idx "c1s4a.l131FillWorkVertsA") (idx "c1s4a.l131Phase4WorkVerts")) (by first | mem_step | simp [l131S4AMod]))
      m_l131FillWorkVertsA m_l131Phase4WorkVerts
  have m_l131Stage4AHi := l131Stage4AHi_meets (w := w) (hpl.get (n := "c1s4a.l131Stage4AHi")
      (b := fun idx => l131Stage4AHi (idx "c1s4a.l131RunPhase4Post") (idx "c1s4a.l131RunPhase4Verts"))
      (by first | mem_step | simp [l131S4AMod])) m_l131RunPhase4Post m_l131RunPhase4Verts
  exact l131Stage4A_meets (w := w) (hpl.get (n := "c1s4a.l131Stage4A")
      (b := fun idx => l131Stage4A (idx "c1s4a.l131RunPhase4Peel2") (idx "c1s4a.l131Stage4AHi"))
      (by first | mem_step | simp [l131S4AMod])) m_l131RunPhase4Peel2 m_l131Stage4AHi

/-- The procedures of stage 4B (`l131Stage4B`), with names `"c1s4b.*"`. -/
def l131S4BMod : Module String :=
  ⟨[("c1s4b.l131CalcCapR", fun _ => l131CalcCapR),
    ("c1s4b.l131FillWorkEdgesA", fun _ => l131FillWorkEdgesA),
    ("c1s4b.l131Phase4WorkEdgesAlloc", fun _ => l131Phase4WorkEdgesAlloc),
    ("c1s4b.markSliceVal", fun _ => markSliceVal),
    ("c1s4b.markMappedSliceVal", fun _ => markMappedSliceVal),
    ("c1s4b.markCellsMappedVal", fun idx => markCellsMappedVal (idx "c1s4b.markMappedSliceVal")),
    ("c1s4b.workMarkEdges", fun idx => workMarkEdges (idx "c1s4b.markSliceVal")
      (idx "c1s4b.markCellsMappedVal")),
    ("c1s4b.collectWorkEdges", fun _ => collectWorkEdges),
    ("c1s4b.countBuckets", fun _ => countBuckets),
    ("c1s4b.prefixSumBuckets", fun _ => prefixSumBuckets),
    ("c1s4b.scatterBuckets", fun _ => scatterBuckets),
    ("c1s4b.bucketByOwner", fun idx => bucketByOwner (idx "c1s4b.countBuckets")
      (idx "c1s4b.prefixSumBuckets") (idx "c1s4b.scatterBuckets")),
    ("c1s4b.workCollectBucketEdges", fun idx => workCollectBucketEdges
      (idx "c1s4b.collectWorkEdges") (idx "c1s4b.bucketByOwner")),
    ("c1s4b.l131Phase4WorkEdges", fun idx => l131Phase4WorkEdges (idx "c1s4b.workMarkEdges")
      (idx "c1s4b.workCollectBucketEdges")),
    ("c1s4b.l131RunPhase4Edges", fun idx => l131RunPhase4Edges (idx "c1s4b.l131FillWorkEdgesA")
      (idx "c1s4b.l131Phase4WorkEdgesAlloc") (idx "c1s4b.l131Phase4WorkEdges")),
    ("c1s4b.l131FillEmitSocA", fun _ => l131FillEmitSocA),
    ("c1s4b.emitRelabelSlice", fun _ => emitRelabelSlice),
    ("c1s4b.emitWorkSociety", fun idx => emitWorkSociety (idx "c1s4b.emitRelabelSlice")),
    ("c1s4b.l131Phase4EmitSoc", fun idx => l131Phase4EmitSoc (idx "c1s4b.emitWorkSociety")),
    ("c1s4b.l131RunPhase4Soc", fun idx => l131RunPhase4Soc (idx "c1s4b.l131FillEmitSocA")
      (idx "c1s4b.l131Phase4EmitSoc")),
    ("c1s4b.l131FillWorkRendMC", fun _ => l131FillWorkRendMC),
    ("c1s4b.l131FillWorkRendOrd", fun _ => l131FillWorkRendOrd),
    ("c1s4b.emitNodeMapRelabel", fun _ => emitNodeMapRelabel),
    ("c1s4b.emitSlice", fun _ => emitSlice),
    ("c1s4b.emitCellRelabel", fun idx => emitCellRelabel (idx "c1s4b.emitRelabelSlice")
      (idx "c1s4b.emitSlice")),
    ("c1s4b.workEmitRendHead", fun idx => workEmitRendHead (idx "c1s4b.emitNodeMapRelabel")
      (idx "c1s4b.emitCellRelabel")),
    ("c1s4b.emitWorkOrdCells", fun idx => emitWorkOrdCells (idx "c1s4b.emitCellRelabel")),
    ("c1s4b.l131Phase4WorkRendTail", fun idx => l131Phase4WorkRendTail (idx "c1s4b.emitWorkOrdCells")),
    ("c1s4b.l131Phase4WorkRend", fun idx => l131Phase4WorkRend (idx "c1s4b.workEmitRendHead")
      (idx "c1s4b.l131Phase4WorkRendTail")),
    ("c1s4b.l131RunPhase4Rend", fun idx => l131RunPhase4Rend (idx "c1s4b.l131FillWorkRendMC")
      (idx "c1s4b.l131FillWorkRendOrd") (idx "c1s4b.l131Phase4WorkRend")),
    ("c1s4b.l131Stage4BHi", fun idx => l131Stage4BHi (idx "c1s4b.l131RunPhase4Soc")
      (idx "c1s4b.l131RunPhase4Rend")),
    ("c1s4b.l131Stage4B", fun idx => l131Stage4B (idx "c1s4b.l131CalcCapR") (idx "c1s4b.l131RunPhase4Edges")
      (idx "c1s4b.l131Stage4BHi"))]⟩

public theorem l131S4BMod_noRand : l131S4BMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1s4b.l131Stage4B"` of `l131S4BMod` meets the spec of `l131Stage4B`. -/
public theorem l131S4BMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131S4BMod.Placed p idx) :
    Meets w p (idx "c1s4b.l131Stage4B") ((l131Stage4BSpec w).withCost fun x _ =>
      let u := x.s.u; let o := x.s.o; let o4 := x.o4
      let fE := fun i => (u.R0.cells.getD i emptyCell).edges
      l131Stage4BCost u.G.m o4.annIdxs.length (start fE u.s₀.R.cells.length)
        u.G.m u.G.m o.Γ_w.length u.s₀.R.encode.length u.G.n) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have m_l131CalcCapR := l131CalcCapR_meets (w := w)
      (hpl.get (n := "c1s4b.l131CalcCapR") (b := fun _ => l131CalcCapR) (by first | mem_step | simp [l131S4BMod]))
  have m_l131FillWorkEdgesA := l131FillWorkEdgesA_meets (w := w) (hpl.get
      (n := "c1s4b.l131FillWorkEdgesA") (b := fun _ => l131FillWorkEdgesA) (by first | mem_step | simp [l131S4BMod]))
  have m_l131Phase4WorkEdgesAlloc := l131Phase4WorkEdgesAlloc_meets (w := w) (hpl.get
      (n := "c1s4b.l131Phase4WorkEdgesAlloc") (b := fun _ => l131Phase4WorkEdgesAlloc)
      (by first | mem_step | simp [l131S4BMod]))
  have m_markSliceVal := markSliceVal_meets (w := w) hw1
      (hpl.get (n := "c1s4b.markSliceVal") (b := fun _ => markSliceVal) (by first | mem_step | simp [l131S4BMod]))
  have m_markMappedSliceVal := markMappedSliceVal_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.markMappedSliceVal") (b := fun _ => markMappedSliceVal) (by first | mem_step | simp [l131S4BMod]))
  have m_markCellsMappedVal := markCellsMappedVal_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.markCellsMappedVal")
      (b := fun idx => markCellsMappedVal (idx "c1s4b.markMappedSliceVal")) (by first | mem_step | simp [l131S4BMod]))
      m_markMappedSliceVal
  have m_workMarkEdges := workMarkEdges_meets (w := w) (hpl.get (n := "c1s4b.workMarkEdges")
      (b := fun idx => workMarkEdges (idx "c1s4b.markSliceVal") (idx "c1s4b.markCellsMappedVal"))
      (by first | mem_step | simp [l131S4BMod])) m_markSliceVal m_markCellsMappedVal
  have m_collectWorkEdges := collectWorkEdges_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.collectWorkEdges") (b := fun _ => collectWorkEdges) (by first | mem_step | simp [l131S4BMod]))
  have m_countBuckets := countBuckets_meets (w := w) hw1
      (hpl.get (n := "c1s4b.countBuckets") (b := fun _ => countBuckets) (by first | mem_step | simp [l131S4BMod]))
  have m_prefixSumBuckets := prefixSumBuckets_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.prefixSumBuckets") (b := fun _ => prefixSumBuckets) (by first | mem_step | simp [l131S4BMod]))
  have m_scatterBuckets := scatterBuckets_meets (w := w) hw1
      (hpl.get (n := "c1s4b.scatterBuckets") (b := fun _ => scatterBuckets) (by first | mem_step | simp [l131S4BMod]))
  have m_bucketByOwner := bucketByOwner_meets (w := w) (hpl.get (n := "c1s4b.bucketByOwner") (b :=
      fun idx => bucketByOwner (idx "c1s4b.countBuckets") (idx "c1s4b.prefixSumBuckets")
      (idx "c1s4b.scatterBuckets")) (by first | mem_step | simp [l131S4BMod])) m_countBuckets m_prefixSumBuckets
      m_scatterBuckets
  have m_workCollectBucketEdges := workCollectBucketEdges_meets (w := w) (hpl.get
      (n := "c1s4b.workCollectBucketEdges") (b := fun idx => workCollectBucketEdges
      (idx "c1s4b.collectWorkEdges") (idx "c1s4b.bucketByOwner")) (by first | mem_step | simp [l131S4BMod]))
      m_collectWorkEdges m_bucketByOwner
  have m_l131Phase4WorkEdges := l131Phase4WorkEdges_meets (w := w) (hpl.get
      (n := "c1s4b.l131Phase4WorkEdges") (b := fun idx => l131Phase4WorkEdges
      (idx "c1s4b.workMarkEdges") (idx "c1s4b.workCollectBucketEdges")) (by first | mem_step | simp [l131S4BMod]))
      m_workMarkEdges m_workCollectBucketEdges
  have m_l131RunPhase4Edges := l131RunPhase4Edges_meets (w := w) (hpl.get
      (n := "c1s4b.l131RunPhase4Edges") (b := fun idx => l131RunPhase4Edges
      (idx "c1s4b.l131FillWorkEdgesA") (idx "c1s4b.l131Phase4WorkEdgesAlloc")
      (idx "c1s4b.l131Phase4WorkEdges")) (by first | mem_step | simp [l131S4BMod])) m_l131FillWorkEdgesA
      m_l131Phase4WorkEdgesAlloc m_l131Phase4WorkEdges
  have m_l131FillEmitSocA := l131FillEmitSocA_meets (w := w)
      (hpl.get (n := "c1s4b.l131FillEmitSocA") (b := fun _ => l131FillEmitSocA) (by first | mem_step | simp [l131S4BMod]))
  have m_emitRelabelSlice := emitRelabelSlice_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.emitRelabelSlice") (b := fun _ => emitRelabelSlice) (by first | mem_step | simp [l131S4BMod]))
  have m_emitWorkSociety := emitWorkSociety_meets (w := w) hw4 (hpl.get
      (n := "c1s4b.emitWorkSociety")
      (b := fun idx => emitWorkSociety (idx "c1s4b.emitRelabelSlice")) (by first | mem_step | simp [l131S4BMod]))
      m_emitRelabelSlice
  have m_l131Phase4EmitSoc := l131Phase4EmitSoc_meets (w := w) (hpl.get (n := "c1s4b.l131Phase4EmitSoc")
      (b := fun idx => l131Phase4EmitSoc (idx "c1s4b.emitWorkSociety")) (by first | mem_step | simp [l131S4BMod]))
      m_emitWorkSociety
  have m_l131RunPhase4Soc := l131RunPhase4Soc_meets (w := w) (hpl.get (n := "c1s4b.l131RunPhase4Soc")
      (b := fun idx => l131RunPhase4Soc (idx "c1s4b.l131FillEmitSocA") (idx "c1s4b.l131Phase4EmitSoc"))
      (by first | mem_step | simp [l131S4BMod])) m_l131FillEmitSocA m_l131Phase4EmitSoc
  have m_l131FillWorkRendMC := l131FillWorkRendMC_meets (w := w) (hpl.get
      (n := "c1s4b.l131FillWorkRendMC") (b := fun _ => l131FillWorkRendMC) (by first | mem_step | simp [l131S4BMod]))
  have m_l131FillWorkRendOrd := l131FillWorkRendOrd_meets (w := w) (hpl.get
      (n := "c1s4b.l131FillWorkRendOrd") (b := fun _ => l131FillWorkRendOrd) (by first | mem_step | simp [l131S4BMod]))
  have m_emitNodeMapRelabel := emitNodeMapRelabel_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.emitNodeMapRelabel") (b := fun _ => emitNodeMapRelabel) (by first | mem_step | simp [l131S4BMod]))
  have m_emitSlice := emitSlice_meets (w := w) hw1
      (hpl.get (n := "c1s4b.emitSlice") (b := fun _ => emitSlice) (by first | mem_step | simp [l131S4BMod]))
  have m_emitCellRelabel := emitCellRelabel_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.emitCellRelabel")
      (b := fun idx => emitCellRelabel (idx "c1s4b.emitRelabelSlice") (idx "c1s4b.emitSlice"))
      (by first | mem_step | simp [l131S4BMod])) m_emitRelabelSlice m_emitSlice
  have m_workEmitRendHead := workEmitRendHead_meets (w := w) (hpl.get
      (n := "c1s4b.workEmitRendHead") (b := fun idx => workEmitRendHead
      (idx "c1s4b.emitNodeMapRelabel") (idx "c1s4b.emitCellRelabel")) (by first | mem_step | simp [l131S4BMod]))
      m_emitNodeMapRelabel m_emitCellRelabel
  have m_emitWorkOrdCells := emitWorkOrdCells_meets (w := w) hw1 (hpl.get
      (n := "c1s4b.emitWorkOrdCells")
      (b := fun idx => emitWorkOrdCells (idx "c1s4b.emitCellRelabel")) (by first | mem_step | simp [l131S4BMod]))
      m_emitCellRelabel
  have m_l131Phase4WorkRendTail := l131Phase4WorkRendTail_meets (w := w) (hpl.get
      (n := "c1s4b.l131Phase4WorkRendTail")
      (b := fun idx => l131Phase4WorkRendTail (idx "c1s4b.emitWorkOrdCells")) (by first | mem_step | simp [l131S4BMod]))
      m_emitWorkOrdCells
  have m_l131Phase4WorkRend := l131Phase4WorkRend_meets (w := w) (hpl.get
      (n := "c1s4b.l131Phase4WorkRend") (b := fun idx => l131Phase4WorkRend
      (idx "c1s4b.workEmitRendHead") (idx "c1s4b.l131Phase4WorkRendTail")) (by first | mem_step | simp [l131S4BMod]))
      m_workEmitRendHead m_l131Phase4WorkRendTail
  have m_l131RunPhase4Rend := l131RunPhase4Rend_meets (w := w) (hpl.get (n := "c1s4b.l131RunPhase4Rend")
      (b := fun idx => l131RunPhase4Rend (idx "c1s4b.l131FillWorkRendMC")
      (idx "c1s4b.l131FillWorkRendOrd") (idx "c1s4b.l131Phase4WorkRend")) (by first | mem_step | simp [l131S4BMod]))
      m_l131FillWorkRendMC m_l131FillWorkRendOrd m_l131Phase4WorkRend
  have m_l131Stage4BHi := l131Stage4BHi_meets (w := w) (hpl.get (n := "c1s4b.l131Stage4BHi")
      (b := fun idx => l131Stage4BHi (idx "c1s4b.l131RunPhase4Soc") (idx "c1s4b.l131RunPhase4Rend"))
      (by first | mem_step | simp [l131S4BMod])) m_l131RunPhase4Soc m_l131RunPhase4Rend
  exact l131Stage4B_meets (w := w) (hpl.get (n := "c1s4b.l131Stage4B") (b := fun idx => l131Stage4B
      (idx "c1s4b.l131CalcCapR") (idx "c1s4b.l131RunPhase4Edges") (idx "c1s4b.l131Stage4BHi"))
      (by first | mem_step | simp [l131S4BMod])) m_l131CalcCapR m_l131RunPhase4Edges m_l131Stage4BHi

/-- The procedures of stage 4C (`l131Stage4C`), with names `"c1s4c.*"`. -/
def l131S4CMod : Module String :=
  ⟨[("c1s4c.l131CalcCapCP", fun _ => l131CalcCapCP),
    ("c1s4c.l131FillRadRowsA", fun _ => l131FillRadRowsA),
    ("c1s4c.emitLayerRunH", fun _ => emitLayerRunH),
    ("c1s4c.emitLayerRunV", fun _ => emitLayerRunV),
    ("c1s4c.emitLayerCoords", fun idx => emitLayerCoords (idx "c1s4c.emitLayerRunH")
      (idx "c1s4c.emitLayerRunV")),
    ("c1s4c.appendOrientedSeg", fun _ => appendOrientedSeg),
    ("c1s4c.appendHorizEdge", fun idx => appendHorizEdge (idx "c1s4c.appendOrientedSeg")),
    ("c1s4c.appendVertEdge", fun idx => appendVertEdge (idx "c1s4c.appendOrientedSeg")),
    ("c1s4c.appendWallCoordEdge", fun idx => appendWallCoordEdge (idx "c1s4c.appendHorizEdge")
      (idx "c1s4c.appendVertEdge")),
    ("c1s4c.traceWallCoordCycle", fun idx => traceWallCoordCycle (idx "c1s4c.appendWallCoordEdge")),
    ("c1s4c.traceFromWallDesc", fun idx => traceFromWallDesc (idx "c1s4c.traceWallCoordCycle")),
    ("c1s4c.emitRelabelSlice", fun _ => emitRelabelSlice),
    ("c1s4c.emitSlice", fun _ => emitSlice),
    ("c1s4c.emitRelabCycle", fun idx => emitRelabCycle (idx "c1s4c.emitRelabelSlice")
      (idx "c1s4c.emitSlice")),
    ("c1s4c.zeroArr", fun _ => zeroArr),
    ("c1s4c.zeroFour", fun idx => zeroFour (idx "c1s4c.zeroArr")),
    ("c1s4c.liftOneRing", fun idx => liftOneRing (idx "c1s4c.emitLayerCoords")
      (idx "c1s4c.traceFromWallDesc") (idx "c1s4c.emitRelabCycle") (idx "c1s4c.zeroFour")),
    ("c1s4c.liftAllRings", fun idx => liftAllRings (idx "c1s4c.liftOneRing")),
    ("c1s4c.l131Phase4Rings", fun idx => l131Phase4Rings (idx "c1s4c.liftAllRings")),
    ("c1s4c.fillIdArr", fun _ => fillIdArr),
    ("c1s4c.readRowLeft", fun idx => readRowLeft (idx "c1s4c.appendHorizEdge")),
    ("c1s4c.readRowFromDesc", fun idx => readRowFromDesc (idx "c1s4c.readRowLeft")),
    ("c1s4c.findLastHit", fun _ => findLastHit),
    ("c1s4c.findFirstHit", fun _ => findFirstHit),
    ("c1s4c.trimRemapRow", fun idx => trimRemapRow (idx "c1s4c.findLastHit")
      (idx "c1s4c.findFirstHit")),
    ("c1s4c.buildOneRadial", fun idx => buildOneRadial (idx "c1s4c.readRowFromDesc")
      (idx "c1s4c.trimRemapRow") (idx "c1s4c.zeroArr")),
    ("c1s4c.buildAllRadials", fun idx => buildAllRadials (idx "c1s4c.buildOneRadial")),
    ("c1s4c.emitMarkedRows", fun _ => emitMarkedRows),
    ("c1s4c.l131Phase4RadialsRows", fun idx => l131Phase4RadialsRows (idx "c1s4c.fillIdArr")
      (idx "c1s4c.buildAllRadials") (idx "c1s4c.emitMarkedRows")),
    ("c1s4c.l131RunPhase4RingsRad", fun idx => l131RunPhase4RingsRad (idx "c1s4c.l131FillRadRowsA")
      (idx "c1s4c.l131Phase4Rings") (idx "c1s4c.l131Phase4RadialsRows")),
    ("c1s4c.l131WriteHeaderA", fun _ => l131WriteHeaderA),
    ("c1s4c.l131WriteHeaderB", fun _ => l131WriteHeaderB),
    ("c1s4c.l131Stage4CHi", fun idx => l131Stage4CHi (idx "c1s4c.l131WriteHeaderA")
      (idx "c1s4c.l131WriteHeaderB")),
    ("c1s4c.l131Stage4C", fun idx => l131Stage4C (idx "c1s4c.l131CalcCapCP")
      (idx "c1s4c.l131RunPhase4RingsRad") (idx "c1s4c.l131Stage4CHi"))]⟩

public theorem l131S4CMod_noRand : l131S4CMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1s4c.l131Stage4C"` of `l131S4CMod` meets the spec of `l131Stage4C`. -/
public theorem l131S4CMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131S4CMod.Placed p idx) :
    Meets w p (idx "c1s4c.l131Stage4C") ((l131Stage4CSpec w).withCost fun x _ =>
      l131Stage4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have m_l131CalcCapCP := l131CalcCapCP_meets (w := w)
      (hpl.get (n := "c1s4c.l131CalcCapCP") (b := fun _ => l131CalcCapCP) (by first | mem_step | simp [l131S4CMod]))
  have m_l131FillRadRowsA := l131FillRadRowsA_meets (w := w)
      (hpl.get (n := "c1s4c.l131FillRadRowsA") (b := fun _ => l131FillRadRowsA) (by first | mem_step | simp [l131S4CMod]))
  have m_emitLayerRunH := emitLayerRunH_meets (w := w) hw1
      (hpl.get (n := "c1s4c.emitLayerRunH") (b := fun _ => emitLayerRunH) (by first | mem_step | simp [l131S4CMod]))
  have m_emitLayerRunV := emitLayerRunV_meets (w := w) hw1
      (hpl.get (n := "c1s4c.emitLayerRunV") (b := fun _ => emitLayerRunV) (by first | mem_step | simp [l131S4CMod]))
  have m_emitLayerCoords := emitLayerCoords_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.emitLayerCoords")
      (b := fun idx => emitLayerCoords (idx "c1s4c.emitLayerRunH") (idx "c1s4c.emitLayerRunV"))
      (by first | mem_step | simp [l131S4CMod])) m_emitLayerRunH m_emitLayerRunV
  have m_appendOrientedSeg := appendOrientedSeg_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.appendOrientedSeg") (b := fun _ => appendOrientedSeg) (by first | mem_step | simp [l131S4CMod]))
  have m_appendHorizEdge := appendHorizEdge_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.appendHorizEdge")
      (b := fun idx => appendHorizEdge (idx "c1s4c.appendOrientedSeg")) (by first | mem_step | simp [l131S4CMod]))
      m_appendOrientedSeg
  have m_appendVertEdge := appendVertEdge_meets (w := w) hw1 (hpl.get (n := "c1s4c.appendVertEdge")
      (b := fun idx => appendVertEdge (idx "c1s4c.appendOrientedSeg")) (by first | mem_step | simp [l131S4CMod]))
      m_appendOrientedSeg
  have m_appendWallCoordEdge := appendWallCoordEdge_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.appendWallCoordEdge") (b := fun idx => appendWallCoordEdge
      (idx "c1s4c.appendHorizEdge") (idx "c1s4c.appendVertEdge")) (by first | mem_step | simp [l131S4CMod]))
      m_appendHorizEdge m_appendVertEdge
  have m_traceWallCoordCycle := traceWallCoordCycle_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.traceWallCoordCycle")
      (b := fun idx => traceWallCoordCycle (idx "c1s4c.appendWallCoordEdge")) (by first | mem_step | simp [l131S4CMod]))
      m_appendWallCoordEdge
  have m_traceFromWallDesc := traceFromWallDesc_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.traceFromWallDesc")
      (b := fun idx => traceFromWallDesc (idx "c1s4c.traceWallCoordCycle")) (by first | mem_step | simp [l131S4CMod]))
      m_traceWallCoordCycle
  have m_emitRelabelSlice := emitRelabelSlice_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.emitRelabelSlice") (b := fun _ => emitRelabelSlice) (by first | mem_step | simp [l131S4CMod]))
  have m_emitSlice := emitSlice_meets (w := w) hw1
      (hpl.get (n := "c1s4c.emitSlice") (b := fun _ => emitSlice) (by first | mem_step | simp [l131S4CMod]))
  have m_emitRelabCycle := emitRelabCycle_meets (w := w) hw1 (hpl.get (n := "c1s4c.emitRelabCycle")
      (b := fun idx => emitRelabCycle (idx "c1s4c.emitRelabelSlice") (idx "c1s4c.emitSlice"))
      (by first | mem_step | simp [l131S4CMod])) m_emitRelabelSlice m_emitSlice
  have m_zeroArr := zeroArr_meets (w := w)
      (hpl.get (n := "c1s4c.zeroArr") (b := fun _ => zeroArr) (by first | mem_step | simp [l131S4CMod]))
  have m_zeroFour := zeroFour_meets (w := w) hw1 (hpl.get (n := "c1s4c.zeroFour")
      (b := fun idx => zeroFour (idx "c1s4c.zeroArr")) (by first | mem_step | simp [l131S4CMod])) m_zeroArr
  have m_liftOneRing := liftOneRing_meets (w := w) hw1 (hpl.get (n := "c1s4c.liftOneRing") (b := fun
      idx => liftOneRing (idx "c1s4c.emitLayerCoords") (idx "c1s4c.traceFromWallDesc")
      (idx "c1s4c.emitRelabCycle") (idx "c1s4c.zeroFour")) (by first | mem_step | simp [l131S4CMod])) m_emitLayerCoords
      m_traceFromWallDesc m_emitRelabCycle m_zeroFour
  have m_liftAllRings := liftAllRings_meets (w := w) hw1 (hpl.get (n := "c1s4c.liftAllRings")
      (b := fun idx => liftAllRings (idx "c1s4c.liftOneRing")) (by first | mem_step | simp [l131S4CMod])) m_liftOneRing
  have m_l131Phase4Rings := l131Phase4Rings_meets (w := w) (hpl.get (n := "c1s4c.l131Phase4Rings")
      (b := fun idx => l131Phase4Rings (idx "c1s4c.liftAllRings")) (by first | mem_step | simp [l131S4CMod]))
      m_liftAllRings
  have m_fillIdArr := fillIdArr_meets (w := w) hw1
      (hpl.get (n := "c1s4c.fillIdArr") (b := fun _ => fillIdArr) (by first | mem_step | simp [l131S4CMod]))
  have m_readRowLeft := readRowLeft_meets (w := w) hw1 (hpl.get (n := "c1s4c.readRowLeft")
      (b := fun idx => readRowLeft (idx "c1s4c.appendHorizEdge")) (by first | mem_step | simp [l131S4CMod]))
      m_appendHorizEdge
  have m_readRowFromDesc := readRowFromDesc_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.readRowFromDesc") (b := fun idx => readRowFromDesc (idx "c1s4c.readRowLeft"))
      (by first | mem_step | simp [l131S4CMod])) m_readRowLeft
  have m_findLastHit := findLastHit_meets (w := w) hw1
      (hpl.get (n := "c1s4c.findLastHit") (b := fun _ => findLastHit) (by first | mem_step | simp [l131S4CMod]))
  have m_findFirstHit := findFirstHit_meets (w := w) hw1
      (hpl.get (n := "c1s4c.findFirstHit") (b := fun _ => findFirstHit) (by first | mem_step | simp [l131S4CMod]))
  have m_trimRemapRow := trimRemapRow_meets (w := w) hw1 (hpl.get (n := "c1s4c.trimRemapRow")
      (b := fun idx => trimRemapRow (idx "c1s4c.findLastHit") (idx "c1s4c.findFirstHit"))
      (by first | mem_step | simp [l131S4CMod])) m_findLastHit m_findFirstHit
  have m_buildOneRadial := buildOneRadial_meets (w := w) hw1 (hpl.get (n := "c1s4c.buildOneRadial")
      (b := fun idx => buildOneRadial (idx "c1s4c.readRowFromDesc") (idx "c1s4c.trimRemapRow")
      (idx "c1s4c.zeroArr")) (by first | mem_step | simp [l131S4CMod])) m_readRowFromDesc m_trimRemapRow m_zeroArr
  have m_buildAllRadials := buildAllRadials_meets (w := w) hw1 (hpl.get
      (n := "c1s4c.buildAllRadials") (b := fun idx => buildAllRadials (idx "c1s4c.buildOneRadial"))
      (by first | mem_step | simp [l131S4CMod])) m_buildOneRadial
  have m_emitMarkedRows := emitMarkedRows_meets (w := w) hw1
      (hpl.get (n := "c1s4c.emitMarkedRows") (b := fun _ => emitMarkedRows) (by first | mem_step | simp [l131S4CMod]))
  have m_l131Phase4RadialsRows := l131Phase4RadialsRows_meets (w := w) (hpl.get
      (n := "c1s4c.l131Phase4RadialsRows") (b := fun idx => l131Phase4RadialsRows
      (idx "c1s4c.fillIdArr") (idx "c1s4c.buildAllRadials") (idx "c1s4c.emitMarkedRows"))
      (by first | mem_step | simp [l131S4CMod])) m_fillIdArr m_buildAllRadials m_emitMarkedRows
  have m_l131RunPhase4RingsRad := l131RunPhase4RingsRad_meets (w := w) (hpl.get
      (n := "c1s4c.l131RunPhase4RingsRad") (b := fun idx => l131RunPhase4RingsRad
      (idx "c1s4c.l131FillRadRowsA") (idx "c1s4c.l131Phase4Rings") (idx "c1s4c.l131Phase4RadialsRows"))
      (by first | mem_step | simp [l131S4CMod])) m_l131FillRadRowsA m_l131Phase4Rings m_l131Phase4RadialsRows
  have m_l131WriteHeaderA := l131WriteHeaderA_meets (w := w)
      (hpl.get (n := "c1s4c.l131WriteHeaderA") (b := fun _ => l131WriteHeaderA) (by first | mem_step | simp [l131S4CMod]))
  have m_l131WriteHeaderB := l131WriteHeaderB_meets (w := w)
      (hpl.get (n := "c1s4c.l131WriteHeaderB") (b := fun _ => l131WriteHeaderB) (by first | mem_step | simp [l131S4CMod]))
  have m_l131Stage4CHi := l131Stage4CHi_meets (w := w) (hpl.get (n := "c1s4c.l131Stage4CHi")
      (b := fun idx => l131Stage4CHi (idx "c1s4c.l131WriteHeaderA") (idx "c1s4c.l131WriteHeaderB"))
      (by first | mem_step | simp [l131S4CMod])) m_l131WriteHeaderA m_l131WriteHeaderB
  exact l131Stage4C_meets (w := w) (hpl.get (n := "c1s4c.l131Stage4C") (b := fun idx => l131Stage4C
      (idx "c1s4c.l131CalcCapCP") (idx "c1s4c.l131RunPhase4RingsRad") (idx "c1s4c.l131Stage4CHi"))
      (by first | mem_step | simp [l131S4CMod])) m_l131CalcCapCP m_l131RunPhase4RingsRad m_l131Stage4CHi

end

end MinorDecomp.Wall
