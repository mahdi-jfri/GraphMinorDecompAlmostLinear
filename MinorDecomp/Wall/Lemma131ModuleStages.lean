module

public import MinorDecomp.Wall.Lemma131Algo
public import WordRAM.Module
public import MinorDecomp.Nest.ScanAlgo
public import MinorDecomp.Wall.Lemma131Bucket
public import MinorDecomp.Wall.Lemma131EdgeMaps
public import MinorDecomp.Wall.Lemma131EmitEncode
public import MinorDecomp.Wall.Lemma131Exec2
public import MinorDecomp.Wall.Lemma131Exec3A
public import MinorDecomp.Wall.Lemma131Exec3B
public import MinorDecomp.Wall.Lemma131Exec3BMath
public import MinorDecomp.Wall.Lemma131Marks
public import MinorDecomp.Wall.Lemma131ModuleCost
public import MinorDecomp.Wall.Lemma131PeelAlgo
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Wall.Lemma131Phase1
public import MinorDecomp.Wall.Lemma131Phase1CA
public import MinorDecomp.Wall.Lemma131Phase2
public import MinorDecomp.Wall.Lemma131Phase3Sph
public import MinorDecomp.Wall.Lemma131Phase3Trace
public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131RefineAlgo
public import MinorDecomp.Wall.Lemma131RingsAlgo
public import MinorDecomp.Wall.Lemma131RunPhase3A
public import MinorDecomp.Wall.Lemma131RunPhase3B
public import MinorDecomp.Wall.Lemma131RunPhases12
public import MinorDecomp.Wall.Lemma131SphereAlgo
public import MinorDecomp.Wall.Lemma131SphereDriver
public import MinorDecomp.Wall.Lemma131TraceAlgo
public import MinorDecomp.Wall.Lemma131UnpackCells
public import MinorDecomp.Wall.Lemma131UnpackMap
public import MinorDecomp.Wall.Lemma131WallCycles
public import MinorDecomp.Wall.Lemma131WallRead
public import MinorDecomp.Wall.Lemma131WallSlice
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The modules of the stages of Lemma 13.1

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
calls seven parts below its top: the slice of the wall, Claim 13.A on `W₀`, and stages 2, 3A, 3B,
4A and 4B. This file puts the procedures of each part in one module, with its own prefix for the
names (`"c1sl."`, `"c1rc."`, `"c1s2."`, `"c1s3a."`, `"c1s3b."`, `"c1s4a."`, `"c1s4b."`). A
procedure that two parts call is in both, under two names. For each part, `*_meets` proves that
its entry meets its spec in every program that places the module, when `16 < 2 ^ w`. The proofs
only compose the `*_meets` theorems of the procedures.

Claim 13.A itself is not in `l131RunCAMod`: it is at the name `"c1ca." ++ caEntry`, and comes from
`claim13A_algo` (`Lemma131Module.lean`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- The procedures of the slice of the wall to `Q × Q` (`l131SliceWallToQ`), with names `"c1sl.*"`.
-/
def l131SliceMod : Module String :=
  ⟨[("c1sl.l131SliceAlloc", fun _ => l131SliceAlloc),
    ("c1sl.l131FillSliceH", fun _ => l131FillSliceH),
    ("c1sl.copySlice", fun _ => WordRAM.Std.copySlice),
    ("c1sl.sliceGridCsr", fun idx => sliceGridCsr (idx "c1sl.copySlice")),
    ("c1sl.sliceWallBt", fun idx => sliceWallBt (idx "c1sl.copySlice")),
    ("c1sl.sliceWallHoriz", fun idx => sliceWallHoriz (idx "c1sl.sliceGridCsr")
      (idx "c1sl.sliceWallBt")),
    ("c1sl.l131SliceH", fun idx => l131SliceH (idx "c1sl.l131FillSliceH") (idx "c1sl.sliceWallHoriz")),
    ("c1sl.sliceWallVert", fun idx => sliceWallVert (idx "c1sl.sliceGridCsr")),
    ("c1sl.l131SliceV", fun idx => l131SliceV (idx "c1sl.sliceWallVert")),
    ("c1sl.l131SliceWallToQ", fun idx => l131SliceWallToQ (idx "c1sl.l131SliceAlloc")
      (idx "c1sl.l131SliceH") (idx "c1sl.l131SliceV"))]⟩

public theorem l131SliceMod_noRand : l131SliceMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1sl.l131SliceWallToQ"` of `l131SliceMod` meets the spec of `l131SliceWallToQ`. -/
public theorem l131SliceMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131SliceMod.Placed p idx) :
    Meets w p (idx "c1sl.l131SliceWallToQ") ((l131SliceWallToQSpec w).withCost fun (s, _, _, _) _ =>
      l131SliceCost (wallStateHeight s.p s.σ) s.G.n s.G.m) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have m_l131SliceAlloc := l131SliceAlloc_meets (w := w)
      (hpl.get (n := "c1sl.l131SliceAlloc") (b := fun _ => l131SliceAlloc) (by first | mem_step | simp [l131SliceMod]))
  have m_l131FillSliceH := l131FillSliceH_meets (w := w)
      (hpl.get (n := "c1sl.l131FillSliceH") (b := fun _ => l131FillSliceH) (by first | mem_step | simp [l131SliceMod]))
  have m_copySlice := WordRAM.Std.copySlice_meets (w := w)
      (hpl.get (n := "c1sl.copySlice") (b := fun _ => WordRAM.Std.copySlice) (by first | mem_step | simp [l131SliceMod]))
  have m_sliceGridCsr := sliceGridCsr_meets (w := w) hw1 (hpl.get (n := "c1sl.sliceGridCsr")
      (b := fun idx => sliceGridCsr (idx "c1sl.copySlice")) (by first | mem_step | simp [l131SliceMod])) m_copySlice
  have m_sliceWallBt := sliceWallBt_meets (w := w) hw1 (hpl.get (n := "c1sl.sliceWallBt")
      (b := fun idx => sliceWallBt (idx "c1sl.copySlice")) (by first | mem_step | simp [l131SliceMod])) m_copySlice
  have m_sliceWallHoriz := sliceWallHoriz_meets (w := w) (hpl.get (n := "c1sl.sliceWallHoriz")
      (b := fun idx => sliceWallHoriz (idx "c1sl.sliceGridCsr") (idx "c1sl.sliceWallBt"))
      (by first | mem_step | simp [l131SliceMod])) m_sliceGridCsr m_sliceWallBt
  have m_l131SliceH := l131SliceH_meets (w := w) (hpl.get (n := "c1sl.l131SliceH")
      (b := fun idx => l131SliceH (idx "c1sl.l131FillSliceH") (idx "c1sl.sliceWallHoriz"))
      (by first | mem_step | simp [l131SliceMod])) m_l131FillSliceH m_sliceWallHoriz
  have m_sliceWallVert := sliceWallVert_meets (w := w) (hpl.get (n := "c1sl.sliceWallVert")
      (b := fun idx => sliceWallVert (idx "c1sl.sliceGridCsr")) (by first | mem_step | simp [l131SliceMod]))
      m_sliceGridCsr
  have m_l131SliceV := l131SliceV_meets (w := w) (hpl.get (n := "c1sl.l131SliceV")
      (b := fun idx => l131SliceV (idx "c1sl.sliceWallVert")) (by first | mem_step | simp [l131SliceMod])) m_sliceWallVert
  exact l131SliceWallToQ_meets (w := w) (hpl.get (n := "c1sl.l131SliceWallToQ") (b := fun idx =>
      l131SliceWallToQ (idx "c1sl.l131SliceAlloc") (idx "c1sl.l131SliceH") (idx "c1sl.l131SliceV"))
      (by first | mem_step | simp [l131SliceMod])) m_l131SliceAlloc m_l131SliceH m_l131SliceV

/-- The procedures of Claim 13.A on `W₀` (`l131Phase1RunCA`), with Claim 13.A itself at the name
`"c1ca." ++ caEntry`, with names `"c1rc.*"`. -/
def l131RunCAMod (caEntry : String) : Module String :=
  ⟨[("c1rc.l131FillCADescHead", fun _ => l131FillCADescHead),
    ("c1rc.l131FillCADescTail", fun _ => l131FillCADescTail),
    ("c1rc.claim13AFromDesc", fun idx => claim13AFromDesc (idx ("c1ca." ++ caEntry))),
    ("c1rc.l131Phase1RunCA", fun idx => l131Phase1RunCA (idx "c1rc.l131FillCADescHead")
      (idx "c1rc.l131FillCADescTail") (idx "c1rc.claim13AFromDesc"))]⟩

public theorem l131RunCAMod_noRand (caEntry : String) : (l131RunCAMod caEntry).NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1rc.l131Phase1RunCA"` of `l131RunCAMod` meets the spec of `l131Phase1RunCA`. -/
public theorem l131RunCAMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} {C_disk : ℕ}
    {caEntry : String}
    (_hw16 : 16 < 2 ^ w) (hpl : (l131RunCAMod caEntry).Placed p idx)
    (hCA : Meets w p (idx ("c1ca." ++ caEntry)) (claim13ASpec w C_disk)) :
    Meets w p (idx "c1rc.l131Phase1RunCA") (l131Phase1RunCASpec w C_disk) := by
  have m_l131FillCADescHead := l131FillCADescHead_meets (w := w) (hpl.get (n := "c1rc.l131FillCADescHead")
      (b := fun _ => l131FillCADescHead) (by first | mem_step | simp [l131RunCAMod]))
  have m_l131FillCADescTail := l131FillCADescTail_meets (w := w) (hpl.get (n := "c1rc.l131FillCADescTail")
      (b := fun _ => l131FillCADescTail) (by first | mem_step | simp [l131RunCAMod]))
  have m_claim13AFromDesc := claim13AFromDesc_meets (w := w) (hpl.get (n := "c1rc.claim13AFromDesc")
      (b := fun idx => claim13AFromDesc (idx ("c1ca." ++ caEntry))) (by first | mem_step | simp [l131RunCAMod])) hCA
  exact l131Phase1RunCA_meets (w := w) (hpl.get (n := "c1rc.l131Phase1RunCA") (b := fun idx =>
      l131Phase1RunCA (idx "c1rc.l131FillCADescHead") (idx "c1rc.l131FillCADescTail")
      (idx "c1rc.claim13AFromDesc")) (by first | mem_step | simp [l131RunCAMod])) m_l131FillCADescHead m_l131FillCADescTail
      m_claim13AFromDesc

/-- The procedures of stage 2 (`l131Stage2`), with names `"c1s2.*"`. -/
def l131S2Mod : Module String :=
  ⟨[("c1s2.l131BuildWallDesc", fun _ => l131BuildWallDesc),
    ("c1s2.l131FillP2Meta", fun _ => l131FillP2Meta),
    ("c1s2.l131Phase2PrepAlloc", fun _ => l131Phase2PrepAlloc),
    ("c1s2.markSliceVal", fun _ => markSliceVal),
    ("c1s2.buildDelEdgeToG", fun _ => buildDelEdgeToG),
    ("c1s2.buildCompEdgeMaps", fun _ => buildCompEdgeMaps),
    ("c1s2.prepCompassEdges", fun idx => prepCompassEdges (idx "c1s2.buildDelEdgeToG")
      (idx "c1s2.buildCompEdgeMaps")),
    ("c1s2.l131Phase2PrepEdges", fun idx => l131Phase2PrepEdges (idx "c1s2.markSliceVal")
      (idx "c1s2.prepCompassEdges")),
    ("c1s2.unpackMapTables", fun _ => unpackMapTables),
    ("c1s2.l131Phase2PrepMap", fun idx => l131Phase2PrepMap (idx "c1s2.unpackMapTables")),
    ("c1s2.l131FillP2Rec", fun _ => l131FillP2Rec),
    ("c1s2.l131RunPhase2A", fun idx => l131RunPhase2A (idx "c1s2.l131FillP2Meta")
      (idx "c1s2.l131Phase2PrepAlloc") (idx "c1s2.l131Phase2PrepEdges") (idx "c1s2.l131Phase2PrepMap")
      (idx "c1s2.l131FillP2Rec")),
    ("c1s2.l131Stage2A", fun idx => l131Stage2A (idx "c1s2.l131BuildWallDesc") (idx "c1s2.l131RunPhase2A")),
    ("c1s2.l131Phase2RefineAlloc", fun _ => l131Phase2RefineAlloc),
    ("c1s2.copyRelabelSlice", fun _ => copyRelabelSlice),
    ("c1s2.unpackCellRelField", fun idx => unpackCellRelField (idx "c1s2.copyRelabelSlice")),
    ("c1s2.copyMarkCellEdges", fun _ => copyMarkCellEdges),
    ("c1s2.unpackCellEdgeField", fun idx => unpackCellEdgeField (idx "c1s2.copyMarkCellEdges")),
    ("c1s2.unpackOneCell", fun idx => unpackOneCell (idx "c1s2.unpackCellRelField")
      (idx "c1s2.unpackCellEdgeField")),
    ("c1s2.unpackCells", fun idx => unpackCells (idx "c1s2.unpackOneCell")),
    ("c1s2.readCoreEdge", fun _ => readCoreEdge),
    ("c1s2.readCoreFromDesc", fun idx => readCoreFromDesc (idx "c1s2.readCoreEdge")),
    ("c1s2.l131Phase2UnpackCore", fun idx => l131Phase2UnpackCore (idx "c1s2.unpackCells")
      (idx "c1s2.readCoreFromDesc")),
    ("c1s2.l131WriteTracedDesc", fun _ => l131WriteTracedDesc),
    ("c1s2.writeQuad", fun _ => writeQuad),
    ("c1s2.addMapEdge", fun idx => addMapEdge (idx "c1s2.writeQuad")),
    ("c1s2.refineCell3", fun idx => refineCell3 (idx "c1s2.addMapEdge")),
    ("c1s2.refineOneCell", fun idx => refineOneCell (idx "c1s2.addMapEdge")
      (idx "c1s2.refineCell3")),
    ("c1s2.refineOrdCells", fun idx => refineOrdCells (idx "c1s2.refineOneCell")),
    ("c1s2.l131Phase2RunRefine", fun idx => l131Phase2RunRefine (idx "c1s2.refineOrdCells")),
    ("c1s2.l131RunPhase2B", fun idx => l131RunPhase2B (idx "c1s2.l131Phase2RefineAlloc")
      (idx "c1s2.l131Phase2UnpackCore") (idx "c1s2.l131WriteTracedDesc")
      (idx "c1s2.l131Phase2RunRefine")),
    ("c1s2.l131Stage2B", fun idx => l131Stage2B (idx "c1s2.l131RunPhase2B")),
    ("c1s2.l131Stage2", fun idx => l131Stage2 (idx "c1s2.l131Stage2A") (idx "c1s2.l131Stage2B"))]⟩

public theorem l131S2Mod_noRand : l131S2Mod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1s2.l131Stage2"` of `l131S2Mod` meets the spec of `l131Stage2`. -/
public theorem l131S2Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131S2Mod.Placed p idx) :
    Meets w p (idx "c1s2.l131Stage2") ((l131Stage2Spec w).withCost fun u _ =>
      l131Stage2Cost u.zCnt u.G.m u.origE.length u.s₀.R.map.F u.s₀.R.encode.length
          u.s₀.R.cells.length)
    := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have m_l131BuildWallDesc := l131BuildWallDesc_meets (w := w)
      (hpl.get (n := "c1s2.l131BuildWallDesc") (b := fun _ => l131BuildWallDesc) (by first | mem_step | simp [l131S2Mod]))
  have m_l131FillP2Meta := l131FillP2Meta_meets (w := w)
      (hpl.get (n := "c1s2.l131FillP2Meta") (b := fun _ => l131FillP2Meta) (by first | mem_step | simp [l131S2Mod]))
  have m_l131Phase2PrepAlloc := l131Phase2PrepAlloc_meets (w := w) (hpl.get
      (n := "c1s2.l131Phase2PrepAlloc") (b := fun _ => l131Phase2PrepAlloc) (by first | mem_step | simp [l131S2Mod]))
  have m_markSliceVal := markSliceVal_meets (w := w) hw1
      (hpl.get (n := "c1s2.markSliceVal") (b := fun _ => markSliceVal) (by first | mem_step | simp [l131S2Mod]))
  have m_buildDelEdgeToG := buildDelEdgeToG_meets (w := w) hw1
      (hpl.get (n := "c1s2.buildDelEdgeToG") (b := fun _ => buildDelEdgeToG) (by first | mem_step | simp [l131S2Mod]))
  have m_buildCompEdgeMaps := buildCompEdgeMaps_meets (w := w) hw1 (hpl.get
      (n := "c1s2.buildCompEdgeMaps") (b := fun _ => buildCompEdgeMaps) (by first | mem_step | simp [l131S2Mod]))
  have m_prepCompassEdges := prepCompassEdges_meets (w := w) (hpl.get (n := "c1s2.prepCompassEdges")
      (b := fun idx => prepCompassEdges (idx "c1s2.buildDelEdgeToG") (idx "c1s2.buildCompEdgeMaps"))
      (by first | mem_step | simp [l131S2Mod])) m_buildDelEdgeToG m_buildCompEdgeMaps
  have m_l131Phase2PrepEdges := l131Phase2PrepEdges_meets (w := w) (hpl.get
      (n := "c1s2.l131Phase2PrepEdges")
      (b := fun idx => l131Phase2PrepEdges (idx "c1s2.markSliceVal") (idx "c1s2.prepCompassEdges"))
      (by first | mem_step | simp [l131S2Mod])) m_markSliceVal m_prepCompassEdges
  have m_unpackMapTables := unpackMapTables_meets (w := w) hw1
      (hpl.get (n := "c1s2.unpackMapTables") (b := fun _ => unpackMapTables) (by first | mem_step | simp [l131S2Mod]))
  have m_l131Phase2PrepMap := l131Phase2PrepMap_meets (w := w) (hpl.get (n := "c1s2.l131Phase2PrepMap")
      (b := fun idx => l131Phase2PrepMap (idx "c1s2.unpackMapTables")) (by first | mem_step | simp [l131S2Mod]))
      m_unpackMapTables
  have m_l131FillP2Rec := l131FillP2Rec_meets (w := w)
      (hpl.get (n := "c1s2.l131FillP2Rec") (b := fun _ => l131FillP2Rec) (by first | mem_step | simp [l131S2Mod]))
  have m_l131RunPhase2A := l131RunPhase2A_meets (w := w) (hpl.get (n := "c1s2.l131RunPhase2A") (b := fun
      idx => l131RunPhase2A (idx "c1s2.l131FillP2Meta") (idx "c1s2.l131Phase2PrepAlloc")
      (idx "c1s2.l131Phase2PrepEdges") (idx "c1s2.l131Phase2PrepMap") (idx "c1s2.l131FillP2Rec"))
      (by first | mem_step | simp [l131S2Mod])) m_l131FillP2Meta m_l131Phase2PrepAlloc m_l131Phase2PrepEdges m_l131Phase2PrepMap
      m_l131FillP2Rec
  have m_l131Stage2A := l131Stage2A_meets (w := w) (hpl.get (n := "c1s2.l131Stage2A")
      (b := fun idx => l131Stage2A (idx "c1s2.l131BuildWallDesc") (idx "c1s2.l131RunPhase2A"))
      (by first | mem_step | simp [l131S2Mod])) m_l131BuildWallDesc m_l131RunPhase2A
  have m_l131Phase2RefineAlloc := l131Phase2RefineAlloc_meets (w := w) (hpl.get
      (n := "c1s2.l131Phase2RefineAlloc") (b := fun _ => l131Phase2RefineAlloc) (by first | mem_step | simp [l131S2Mod]))
  have m_copyRelabelSlice := copyRelabelSlice_meets (w := w) hw1
      (hpl.get (n := "c1s2.copyRelabelSlice") (b := fun _ => copyRelabelSlice) (by first | mem_step | simp [l131S2Mod]))
  have m_unpackCellRelField := unpackCellRelField_meets (w := w) hw1 (hpl.get
      (n := "c1s2.unpackCellRelField")
      (b := fun idx => unpackCellRelField (idx "c1s2.copyRelabelSlice")) (by first | mem_step | simp [l131S2Mod]))
      m_copyRelabelSlice
  have m_copyMarkCellEdges := copyMarkCellEdges_meets (w := w) hw1 (hpl.get
      (n := "c1s2.copyMarkCellEdges") (b := fun _ => copyMarkCellEdges) (by first | mem_step | simp [l131S2Mod]))
  have m_unpackCellEdgeField := unpackCellEdgeField_meets (w := w) hw1 (hpl.get
      (n := "c1s2.unpackCellEdgeField")
      (b := fun idx => unpackCellEdgeField (idx "c1s2.copyMarkCellEdges")) (by first | mem_step | simp [l131S2Mod]))
      m_copyMarkCellEdges
  have m_unpackOneCell := unpackOneCell_meets (w := w) hw1 (hpl.get (n := "c1s2.unpackOneCell") (b
      := fun idx => unpackOneCell (idx "c1s2.unpackCellRelField") (idx "c1s2.unpackCellEdgeField"))
      (by first | mem_step | simp [l131S2Mod])) m_unpackCellRelField m_unpackCellEdgeField
  have m_unpackCells := unpackCells_meets (w := w) hw1 (hpl.get (n := "c1s2.unpackCells")
      (b := fun idx => unpackCells (idx "c1s2.unpackOneCell")) (by first | mem_step | simp [l131S2Mod])) m_unpackOneCell
  have m_readCoreEdge := readCoreEdge_meets (w := w) hw1
      (hpl.get (n := "c1s2.readCoreEdge") (b := fun _ => readCoreEdge) (by first | mem_step | simp [l131S2Mod]))
  have m_readCoreFromDesc := readCoreFromDesc_meets (w := w) (hpl.get (n := "c1s2.readCoreFromDesc")
      (b := fun idx => readCoreFromDesc (idx "c1s2.readCoreEdge")) (by first | mem_step | simp [l131S2Mod]))
      m_readCoreEdge
  have m_l131Phase2UnpackCore := l131Phase2UnpackCore_meets (w := w) (hpl.get
      (n := "c1s2.l131Phase2UnpackCore")
      (b := fun idx => l131Phase2UnpackCore (idx "c1s2.unpackCells") (idx "c1s2.readCoreFromDesc"))
      (by first | mem_step | simp [l131S2Mod])) m_unpackCells m_readCoreFromDesc
  have m_l131WriteTracedDesc := l131WriteTracedDesc_meets (w := w) (hpl.get
      (n := "c1s2.l131WriteTracedDesc") (b := fun _ => l131WriteTracedDesc) (by first | mem_step | simp [l131S2Mod]))
  have m_writeQuad := writeQuad_meets (w := w) hw1
      (hpl.get (n := "c1s2.writeQuad") (b := fun _ => writeQuad) (by first | mem_step | simp [l131S2Mod]))
  have m_addMapEdge := addMapEdge_meets (w := w) hw1 (hpl.get (n := "c1s2.addMapEdge")
      (b := fun idx => addMapEdge (idx "c1s2.writeQuad")) (by first | mem_step | simp [l131S2Mod])) m_writeQuad
  have m_refineCell3 := refineCell3_meets (w := w) hw1 (hpl.get (n := "c1s2.refineCell3")
      (b := fun idx => refineCell3 (idx "c1s2.addMapEdge")) (by first | mem_step | simp [l131S2Mod])) m_addMapEdge
  have m_refineOneCell := refineOneCell_meets (w := w) hw1 (hpl.get (n := "c1s2.refineOneCell")
      (b := fun idx => refineOneCell (idx "c1s2.addMapEdge") (idx "c1s2.refineCell3"))
      (by first | mem_step | simp [l131S2Mod])) m_addMapEdge m_refineCell3
  have m_refineOrdCells := refineOrdCells_meets (w := w) hw1 (hpl.get (n := "c1s2.refineOrdCells")
      (b := fun idx => refineOrdCells (idx "c1s2.refineOneCell")) (by first | mem_step | simp [l131S2Mod]))
      m_refineOneCell
  have m_l131Phase2RunRefine := l131Phase2RunRefine_meets (w := w) (hpl.get
      (n := "c1s2.l131Phase2RunRefine")
      (b := fun idx => l131Phase2RunRefine (idx "c1s2.refineOrdCells")) (by first | mem_step | simp [l131S2Mod]))
      m_refineOrdCells
  have m_l131RunPhase2B := l131RunPhase2B_meets (w := w) (hpl.get (n := "c1s2.l131RunPhase2B") (b := fun
      idx => l131RunPhase2B (idx "c1s2.l131Phase2RefineAlloc") (idx "c1s2.l131Phase2UnpackCore")
      (idx "c1s2.l131WriteTracedDesc") (idx "c1s2.l131Phase2RunRefine")) (by first | mem_step | simp [l131S2Mod]))
      m_l131Phase2RefineAlloc m_l131Phase2UnpackCore m_l131WriteTracedDesc m_l131Phase2RunRefine
  have m_l131Stage2B := l131Stage2B_meets (w := w) (hpl.get (n := "c1s2.l131Stage2B")
      (b := fun idx => l131Stage2B (idx "c1s2.l131RunPhase2B")) (by first | mem_step | simp [l131S2Mod])) m_l131RunPhase2B
  exact l131Stage2_meets (w := w) (hpl.get (n := "c1s2.l131Stage2")
      (b := fun idx => l131Stage2 (idx "c1s2.l131Stage2A") (idx "c1s2.l131Stage2B")) (by first | mem_step | simp [l131S2Mod]))
      m_l131Stage2A m_l131Stage2B

/-- The procedures of stage 3A (`l131Stage3A`), with names `"c1s3a.*"`. -/
def l131S3AMod : Module String :=
  ⟨[("c1s3a.l131Phase3TraceAllocA", fun _ => l131Phase3TraceAllocA),
    ("c1s3a.emitLayerRunH", fun _ => emitLayerRunH),
    ("c1s3a.emitLayerRunV", fun _ => emitLayerRunV),
    ("c1s3a.emitLayerCoords", fun idx => emitLayerCoords (idx "c1s3a.emitLayerRunH")
      (idx "c1s3a.emitLayerRunV")),
    ("c1s3a.appendOrientedSeg", fun _ => appendOrientedSeg),
    ("c1s3a.appendHorizEdge", fun idx => appendHorizEdge (idx "c1s3a.appendOrientedSeg")),
    ("c1s3a.appendVertEdge", fun idx => appendVertEdge (idx "c1s3a.appendOrientedSeg")),
    ("c1s3a.appendWallCoordEdge", fun idx => appendWallCoordEdge (idx "c1s3a.appendHorizEdge")
      (idx "c1s3a.appendVertEdge")),
    ("c1s3a.traceWallCoordCycle", fun idx => traceWallCoordCycle (idx "c1s3a.appendWallCoordEdge")),
    ("c1s3a.traceFromWallDesc", fun idx => traceFromWallDesc (idx "c1s3a.traceWallCoordCycle")),
    ("c1s3a.collectNodePositions", fun _ => collectNodePositions),
    ("c1s3a.lookupChord", fun _ => lookupChord),
    ("c1s3a.traceGroundedStep", fun idx => traceGroundedStep (idx "c1s3a.lookupChord")),
    ("c1s3a.traceGroundedCycle", fun idx => traceGroundedCycle (idx "c1s3a.collectNodePositions")
      (idx "c1s3a.traceGroundedStep")),
    ("c1s3a.traceGndFromDesc", fun idx => traceGndFromDesc (idx "c1s3a.traceGroundedCycle")),
    ("c1s3a.zeroArr", fun _ => zeroArr),
    ("c1s3a.zeroFour", fun idx => zeroFour (idx "c1s3a.zeroArr")),
    ("c1s3a.traceBoundaryTrack", fun idx => traceBoundaryTrack (idx "c1s3a.emitLayerCoords")
      (idx "c1s3a.traceFromWallDesc") (idx "c1s3a.traceGndFromDesc") (idx "c1s3a.zeroFour")),
    ("c1s3a.l131Phase3TraceTracks", fun idx => l131Phase3TraceTracks (idx "c1s3a.traceBoundaryTrack")),
    ("c1s3a.l131RunPhase3Trace", fun idx => l131RunPhase3Trace (idx "c1s3a.l131Phase3TraceAllocA")
      (idx "c1s3a.l131Phase3TraceTracks")),
    ("c1s3a.l131PeelBufAlloc", fun _ => l131PeelBufAlloc),
    ("c1s3a.l131FillPeelHead", fun _ => l131FillPeelHead),
    ("c1s3a.l131FillPeelTailRec", fun _ => l131FillPeelTailRec),
    ("c1s3a.markCycleFlags", fun _ => markCycleFlags),
    ("c1s3a.traceRelaxFlag", fun _ => traceRelaxFlag),
    ("c1s3a.traceSideScan", fun idx => traceSideScan (idx "c1s3a.traceRelaxFlag")),
    ("c1s3a.alignCycleBySideAlgo", fun _ => alignCycleBySideAlgo),
    ("c1s3a.peelMapScan", fun idx => peelMapScan (idx "c1s3a.markCycleFlags")
      (idx "c1s3a.traceSideScan") (idx "c1s3a.alignCycleBySideAlgo")),
    ("c1s3a.collectKeptFlags", fun _ => collectKeptFlags),
    ("c1s3a.copyPeeledTables", fun _ => copyPeeledTables),
    ("c1s3a.rewirePeelT1", fun _ => rewirePeelT1),
    ("c1s3a.peelMapBuild", fun idx => peelMapBuild (idx "c1s3a.collectKeptFlags")
      (idx "c1s3a.copyPeeledTables") (idx "c1s3a.rewirePeelT1")),
    ("c1s3a.peelMapSide", fun idx => peelMapSide (idx "c1s3a.peelMapScan")
      (idx "c1s3a.peelMapBuild")),
    ("c1s3a.peelFromDesc", fun idx => peelFromDesc (idx "c1s3a.peelMapSide")),
    ("c1s3a.l131PeelRunWithFaces", fun idx => l131PeelRunWithFaces (idx "c1s3a.l131FillPeelHead")
      (idx "c1s3a.l131FillPeelTailRec") (idx "c1s3a.peelFromDesc")),
    ("c1s3a.l131RunPhase3Peel1", fun idx => l131RunPhase3Peel1 (idx "c1s3a.l131PeelBufAlloc")
      (idx "c1s3a.l131PeelRunWithFaces")),
    ("c1s3a.l131Stage3A", fun idx => l131Stage3A (idx "c1s3a.l131RunPhase3Trace")
      (idx "c1s3a.l131RunPhase3Peel1"))]⟩

public theorem l131S3AMod_noRand : l131S3AMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1s3a.l131Stage3A"` of `l131S3AMod` meets the spec of `l131Stage3A`. -/
public theorem l131S3AMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131S3AMod.Placed p idx) :
    Meets w p (idx "c1s3a.l131Stage3A") ((l131Stage3ASpec w).withCost fun (u, _) _ =>
      l131Stage3ACost (6 * u.σ + 21) u.G.n u.M_fin.F u.G.n) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have m_l131Phase3TraceAllocA := l131Phase3TraceAllocA_meets (w := w) (hpl.get
      (n := "c1s3a.l131Phase3TraceAllocA") (b := fun _ => l131Phase3TraceAllocA) (by first | mem_step | simp [l131S3AMod]))
  have m_emitLayerRunH := emitLayerRunH_meets (w := w) hw1
      (hpl.get (n := "c1s3a.emitLayerRunH") (b := fun _ => emitLayerRunH) (by first | mem_step | simp [l131S3AMod]))
  have m_emitLayerRunV := emitLayerRunV_meets (w := w) hw1
      (hpl.get (n := "c1s3a.emitLayerRunV") (b := fun _ => emitLayerRunV) (by first | mem_step | simp [l131S3AMod]))
  have m_emitLayerCoords := emitLayerCoords_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.emitLayerCoords")
      (b := fun idx => emitLayerCoords (idx "c1s3a.emitLayerRunH") (idx "c1s3a.emitLayerRunV"))
      (by first | mem_step | simp [l131S3AMod])) m_emitLayerRunH m_emitLayerRunV
  have m_appendOrientedSeg := appendOrientedSeg_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.appendOrientedSeg") (b := fun _ => appendOrientedSeg) (by first | mem_step | simp [l131S3AMod]))
  have m_appendHorizEdge := appendHorizEdge_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.appendHorizEdge")
      (b := fun idx => appendHorizEdge (idx "c1s3a.appendOrientedSeg")) (by first | mem_step | simp [l131S3AMod]))
      m_appendOrientedSeg
  have m_appendVertEdge := appendVertEdge_meets (w := w) hw1 (hpl.get (n := "c1s3a.appendVertEdge")
      (b := fun idx => appendVertEdge (idx "c1s3a.appendOrientedSeg")) (by first | mem_step | simp [l131S3AMod]))
      m_appendOrientedSeg
  have m_appendWallCoordEdge := appendWallCoordEdge_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.appendWallCoordEdge") (b := fun idx => appendWallCoordEdge
      (idx "c1s3a.appendHorizEdge") (idx "c1s3a.appendVertEdge")) (by first | mem_step | simp [l131S3AMod]))
      m_appendHorizEdge m_appendVertEdge
  have m_traceWallCoordCycle := traceWallCoordCycle_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.traceWallCoordCycle")
      (b := fun idx => traceWallCoordCycle (idx "c1s3a.appendWallCoordEdge")) (by first | mem_step | simp [l131S3AMod]))
      m_appendWallCoordEdge
  have m_traceFromWallDesc := traceFromWallDesc_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.traceFromWallDesc")
      (b := fun idx => traceFromWallDesc (idx "c1s3a.traceWallCoordCycle")) (by first | mem_step | simp [l131S3AMod]))
      m_traceWallCoordCycle
  have m_collectNodePositions := collectNodePositions_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.collectNodePositions") (b := fun _ => collectNodePositions) (by first | mem_step | simp [l131S3AMod]))
  have m_lookupChord := lookupChord_meets (w := w) hw16
      (hpl.get (n := "c1s3a.lookupChord") (b := fun _ => lookupChord) (by first | mem_step | simp [l131S3AMod]))
  have m_traceGroundedStep := traceGroundedStep_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.traceGroundedStep") (b := fun idx => traceGroundedStep (idx "c1s3a.lookupChord"))
      (by first | mem_step | simp [l131S3AMod])) m_lookupChord
  have m_traceGroundedCycle := traceGroundedCycle_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.traceGroundedCycle") (b := fun idx => traceGroundedCycle
      (idx "c1s3a.collectNodePositions") (idx "c1s3a.traceGroundedStep")) (by first | mem_step | simp [l131S3AMod]))
      m_collectNodePositions m_traceGroundedStep
  have m_traceGndFromDesc := traceGndFromDesc_meets (w := w) (hpl.get
      (n := "c1s3a.traceGndFromDesc")
      (b := fun idx => traceGndFromDesc (idx "c1s3a.traceGroundedCycle")) (by first | mem_step | simp [l131S3AMod]))
      m_traceGroundedCycle
  have m_zeroArr := zeroArr_meets (w := w)
      (hpl.get (n := "c1s3a.zeroArr") (b := fun _ => zeroArr) (by first | mem_step | simp [l131S3AMod]))
  have m_zeroFour := zeroFour_meets (w := w) hw1 (hpl.get (n := "c1s3a.zeroFour")
      (b := fun idx => zeroFour (idx "c1s3a.zeroArr")) (by first | mem_step | simp [l131S3AMod])) m_zeroArr
  have m_traceBoundaryTrack := traceBoundaryTrack_meets (w := w) (hpl.get
      (n := "c1s3a.traceBoundaryTrack") (b := fun idx => traceBoundaryTrack
      (idx "c1s3a.emitLayerCoords") (idx "c1s3a.traceFromWallDesc") (idx "c1s3a.traceGndFromDesc")
      (idx "c1s3a.zeroFour")) (by first | mem_step | simp [l131S3AMod])) m_emitLayerCoords m_traceFromWallDesc
      m_traceGndFromDesc m_zeroFour
  have m_l131Phase3TraceTracks := l131Phase3TraceTracks_meets (w := w) (hpl.get
      (n := "c1s3a.l131Phase3TraceTracks")
      (b := fun idx => l131Phase3TraceTracks (idx "c1s3a.traceBoundaryTrack")) (by first | mem_step | simp [l131S3AMod]))
      m_traceBoundaryTrack
  have m_l131RunPhase3Trace := l131RunPhase3Trace_meets (w := w) (hpl.get
      (n := "c1s3a.l131RunPhase3Trace") (b := fun idx => l131RunPhase3Trace
      (idx "c1s3a.l131Phase3TraceAllocA") (idx "c1s3a.l131Phase3TraceTracks")) (by first | mem_step | simp [l131S3AMod]))
      m_l131Phase3TraceAllocA m_l131Phase3TraceTracks
  have m_l131PeelBufAlloc := l131PeelBufAlloc_meets (w := w)
      (hpl.get (n := "c1s3a.l131PeelBufAlloc") (b := fun _ => l131PeelBufAlloc) (by first | mem_step | simp [l131S3AMod]))
  have m_l131FillPeelHead := l131FillPeelHead_meets (w := w)
      (hpl.get (n := "c1s3a.l131FillPeelHead") (b := fun _ => l131FillPeelHead) (by first | mem_step | simp [l131S3AMod]))
  have m_l131FillPeelTailRec := l131FillPeelTailRec_meets (w := w) (hpl.get
      (n := "c1s3a.l131FillPeelTailRec") (b := fun _ => l131FillPeelTailRec) (by first | mem_step | simp [l131S3AMod]))
  have m_markCycleFlags := markCycleFlags_meets (w := w) hw2
      (hpl.get (n := "c1s3a.markCycleFlags") (b := fun _ => markCycleFlags) (by first | mem_step | simp [l131S3AMod]))
  have m_traceRelaxFlag := traceRelaxFlag_meets (w := w) hw1
      (hpl.get (n := "c1s3a.traceRelaxFlag") (b := fun _ => traceRelaxFlag) (by first | mem_step | simp [l131S3AMod]))
  have m_traceSideScan := traceSideScan_meets (w := w) hw1 (hpl.get (n := "c1s3a.traceSideScan")
      (b := fun idx => traceSideScan (idx "c1s3a.traceRelaxFlag")) (by first | mem_step | simp [l131S3AMod]))
      m_traceRelaxFlag
  have m_alignCycleBySideAlgo := alignCycleBySide_meets (w := w) hw2 (hpl.get
      (n := "c1s3a.alignCycleBySideAlgo") (b := fun _ => alignCycleBySideAlgo) (by first | mem_step | simp [l131S3AMod]))
  have m_peelMapScan := peelMapScan_meets (w := w) (hpl.get (n := "c1s3a.peelMapScan") (b := fun idx
      => peelMapScan (idx "c1s3a.markCycleFlags") (idx "c1s3a.traceSideScan")
      (idx "c1s3a.alignCycleBySideAlgo")) (by first | mem_step | simp [l131S3AMod])) m_markCycleFlags m_traceSideScan
      m_alignCycleBySideAlgo
  have m_collectKeptFlags := collectKeptFlags_meets (w := w) hw2 (hpl.get
      (n := "c1s3a.collectKeptFlags") (b := fun _ => collectKeptFlags) (by first | mem_step | simp [l131S3AMod]))
  have m_copyPeeledTables := copyPeeledTables_meets (w := w) hw1 (hpl.get
      (n := "c1s3a.copyPeeledTables") (b := fun _ => copyPeeledTables) (by first | mem_step | simp [l131S3AMod]))
  have m_rewirePeelT1 := rewirePeelT1_meets (w := w) hw1
      (hpl.get (n := "c1s3a.rewirePeelT1") (b := fun _ => rewirePeelT1) (by first | mem_step | simp [l131S3AMod]))
  have m_peelMapBuild := peelMapBuild_meets (w := w) hw2 (hpl.get (n := "c1s3a.peelMapBuild") (b :=
      fun idx => peelMapBuild (idx "c1s3a.collectKeptFlags") (idx "c1s3a.copyPeeledTables")
      (idx "c1s3a.rewirePeelT1")) (by first | mem_step | simp [l131S3AMod])) m_collectKeptFlags m_copyPeeledTables
      m_rewirePeelT1
  have m_peelMapSide := peelMapSide_meets (w := w) (hpl.get (n := "c1s3a.peelMapSide")
      (b := fun idx => peelMapSide (idx "c1s3a.peelMapScan") (idx "c1s3a.peelMapBuild"))
      (by first | mem_step | simp [l131S3AMod])) m_peelMapScan m_peelMapBuild
  have m_peelFromDesc := peelFromDesc_meets (w := w) (hpl.get (n := "c1s3a.peelFromDesc")
      (b := fun idx => peelFromDesc (idx "c1s3a.peelMapSide")) (by first | mem_step | simp [l131S3AMod])) m_peelMapSide
  have m_l131PeelRunWithFaces := l131PeelRunWithFaces_meets (w := w) (hpl.get
      (n := "c1s3a.l131PeelRunWithFaces") (b := fun idx => l131PeelRunWithFaces
      (idx "c1s3a.l131FillPeelHead") (idx "c1s3a.l131FillPeelTailRec") (idx "c1s3a.peelFromDesc"))
      (by first | mem_step | simp [l131S3AMod])) m_l131FillPeelHead m_l131FillPeelTailRec m_peelFromDesc
  have m_l131RunPhase3Peel1 := l131RunPhase3Peel1_meets (w := w) (hpl.get
      (n := "c1s3a.l131RunPhase3Peel1") (b := fun idx => l131RunPhase3Peel1 (idx "c1s3a.l131PeelBufAlloc")
      (idx "c1s3a.l131PeelRunWithFaces")) (by first | mem_step | simp [l131S3AMod])) m_l131PeelBufAlloc m_l131PeelRunWithFaces
  exact l131Stage3A_meets (w := w) (hpl.get (n := "c1s3a.l131Stage3A")
      (b := fun idx => l131Stage3A (idx "c1s3a.l131RunPhase3Trace") (idx "c1s3a.l131RunPhase3Peel1"))
      (by first | mem_step | simp [l131S3AMod])) m_l131RunPhase3Trace m_l131RunPhase3Peel1

/-- The procedures of stage 3B (`l131Stage3B`), with names `"c1s3b.*"`. -/
def l131S3BMod : Module String :=
  ⟨[("c1s3b.l131CalcCapR", fun _ => l131CalcCapR),
    ("c1s3b.l131FillSphA1", fun _ => l131FillSphA1),
    ("c1s3b.l131FillSphA2", fun _ => l131FillSphA2),
    ("c1s3b.l131Phase3SphPEAlloc", fun _ => l131Phase3SphPEAlloc),
    ("c1s3b.mapLookupArray", fun _ => mapLookupArray),
    ("c1s3b.filterCellsAndFaces", fun _ => filterCellsAndFaces),
    ("c1s3b.spherePostPeel", fun idx => spherePostPeel (idx "c1s3b.mapLookupArray")
      (idx "c1s3b.filterCellsAndFaces")),
    ("c1s3b.l131Phase3SphPost", fun idx => l131Phase3SphPost (idx "c1s3b.spherePostPeel")),
    ("c1s3b.markMappedSliceVal", fun _ => markMappedSliceVal),
    ("c1s3b.markCellsMappedVal", fun idx => markCellsMappedVal (idx "c1s3b.markMappedSliceVal")),
    ("c1s3b.countBuckets", fun _ => countBuckets),
    ("c1s3b.prefixSumBuckets", fun _ => prefixSumBuckets),
    ("c1s3b.scatterBuckets", fun _ => scatterBuckets),
    ("c1s3b.bucketByOwner", fun idx => bucketByOwner (idx "c1s3b.countBuckets")
      (idx "c1s3b.prefixSumBuckets") (idx "c1s3b.scatterBuckets")),
    ("c1s3b.collectCenterEdges", fun _ => collectCenterEdges),
    ("c1s3b.sphereEdgesPhase", fun idx => sphereEdgesPhase (idx "c1s3b.markCellsMappedVal")
      (idx "c1s3b.bucketByOwner") (idx "c1s3b.collectCenterEdges")),
    ("c1s3b.l131Phase3SphEdges", fun idx => l131Phase3SphEdges (idx "c1s3b.sphereEdgesPhase")),
    ("c1s3b.l131RunPhase3SphPE", fun idx => l131RunPhase3SphPE (idx "c1s3b.l131FillSphA1")
      (idx "c1s3b.l131FillSphA2") (idx "c1s3b.l131Phase3SphPEAlloc") (idx "c1s3b.l131Phase3SphPost")
      (idx "c1s3b.l131Phase3SphEdges")),
    ("c1s3b.l131FillSphV", fun _ => l131FillSphV),
    ("c1s3b.markSliceVal", fun _ => markSliceVal),
    ("c1s3b.markCellsVal", fun idx => markCellsVal (idx "c1s3b.markSliceVal")),
    ("c1s3b.sphereMarkVerts", fun idx => sphereMarkVerts (idx "c1s3b.markSliceVal")
      (idx "c1s3b.markCellsVal")),
    ("c1s3b.collectCenterVerts", fun _ => collectCenterVerts),
    ("c1s3b.l131Phase3SphVerts", fun idx => l131Phase3SphVerts (idx "c1s3b.sphereMarkVerts")
      (idx "c1s3b.collectCenterVerts")),
    ("c1s3b.l131RunPhase3SphV", fun idx => l131RunPhase3SphV (idx "c1s3b.l131FillSphV")
      (idx "c1s3b.l131Phase3SphVerts")),
    ("c1s3b.l131FillSphMC", fun _ => l131FillSphMC),
    ("c1s3b.l131FillSphOrd", fun _ => l131FillSphOrd),
    ("c1s3b.emitNodeMap", fun _ => emitNodeMap),
    ("c1s3b.emitSlice", fun _ => emitSlice),
    ("c1s3b.emitCell", fun idx => emitCell (idx "c1s3b.emitSlice")),
    ("c1s3b.sphereEmitHead", fun idx => sphereEmitHead (idx "c1s3b.emitNodeMap")
      (idx "c1s3b.emitCell")),
    ("c1s3b.emitSphOrdCells", fun idx => emitSphOrdCells (idx "c1s3b.emitCell")),
    ("c1s3b.l131Phase3SphEmit", fun idx => l131Phase3SphEmit (idx "c1s3b.sphereEmitHead")
      (idx "c1s3b.emitSphOrdCells")),
    ("c1s3b.l131RunPhase3SphEmit", fun idx => l131RunPhase3SphEmit (idx "c1s3b.l131FillSphMC")
      (idx "c1s3b.l131FillSphOrd") (idx "c1s3b.l131Phase3SphEmit")),
    ("c1s3b.l131Stage3BHi", fun idx => l131Stage3BHi (idx "c1s3b.l131RunPhase3SphV")
      (idx "c1s3b.l131RunPhase3SphEmit")),
    ("c1s3b.l131Stage3B", fun idx => l131Stage3B (idx "c1s3b.l131CalcCapR") (idx "c1s3b.l131RunPhase3SphPE")
      (idx "c1s3b.l131Stage3BHi"))]⟩

public theorem l131S3BMod_noRand : l131S3BMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

set_option maxHeartbeats 2000000 in
/-- The entry `"c1s3b.l131Stage3B"` of `l131S3BMod` meets the spec of `l131Stage3B`. -/
public theorem l131S3BMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131S3BMod.Placed p idx) :
    Meets w p (idx "c1s3b.l131Stage3B") ((l131Stage3BSpec w).withCost fun s _ =>
      l131Stage3BCost s.o.Γ_e.length s.o.Γ_w.length s.u.s₀.R.cells.length s.u.G.m
        s.u.s₀.R.encode.length s.u.G.n s.o.M_sph.F s.o.keptSphIdxs.length
        ((s.o.keptSphIdxs.map Fin.val).map fun i =>
            ((s.u.R0.cells.getD i emptyCell).edges).length).sum
        ((s.o.keptSphIdxs.map Fin.val).map fun i =>
            ((s.u.R0.cells.getD i emptyCell).verts).length).sum)
    := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have m_l131CalcCapR := l131CalcCapR_meets (w := w)
      (hpl.get (n := "c1s3b.l131CalcCapR") (b := fun _ => l131CalcCapR) (by first | mem_step | simp [l131S3BMod]))
  have m_l131FillSphA1 := l131FillSphA1_meets (w := w)
      (hpl.get (n := "c1s3b.l131FillSphA1") (b := fun _ => l131FillSphA1) (by first | mem_step | simp [l131S3BMod]))
  have m_l131FillSphA2 := l131FillSphA2_meets (w := w)
      (hpl.get (n := "c1s3b.l131FillSphA2") (b := fun _ => l131FillSphA2) (by first | mem_step | simp [l131S3BMod]))
  have m_l131Phase3SphPEAlloc := l131Phase3SphPEAlloc_meets280 (w := w) (hpl.get
      (n := "c1s3b.l131Phase3SphPEAlloc") (b := fun _ => l131Phase3SphPEAlloc) (by first | mem_step | simp [l131S3BMod]))
  have m_mapLookupArray := mapLookupArray_meets (w := w) hw1
      (hpl.get (n := "c1s3b.mapLookupArray") (b := fun _ => mapLookupArray) (by first | mem_step | simp [l131S3BMod]))
  have m_filterCellsAndFaces := filterCellsAndFaces_meets (w := w) hw2 (hpl.get
      (n := "c1s3b.filterCellsAndFaces") (b := fun _ => filterCellsAndFaces) (by first | mem_step | simp [l131S3BMod]))
  have m_spherePostPeel := spherePostPeel_meets (w := w) (hpl.get (n := "c1s3b.spherePostPeel") (b
      := fun idx => spherePostPeel (idx "c1s3b.mapLookupArray") (idx "c1s3b.filterCellsAndFaces"))
      (by first | mem_step | simp [l131S3BMod])) m_mapLookupArray m_filterCellsAndFaces
  have m_l131Phase3SphPost := l131Phase3SphPost_meets (w := w) (hpl.get (n := "c1s3b.l131Phase3SphPost")
      (b := fun idx => l131Phase3SphPost (idx "c1s3b.spherePostPeel")) (by first | mem_step | simp [l131S3BMod]))
      m_spherePostPeel
  have m_markMappedSliceVal := markMappedSliceVal_meets (w := w) hw1 (hpl.get
      (n := "c1s3b.markMappedSliceVal") (b := fun _ => markMappedSliceVal) (by first | mem_step | simp [l131S3BMod]))
  have m_markCellsMappedVal := markCellsMappedVal_meets (w := w) hw1 (hpl.get
      (n := "c1s3b.markCellsMappedVal")
      (b := fun idx => markCellsMappedVal (idx "c1s3b.markMappedSliceVal")) (by first | mem_step | simp [l131S3BMod]))
      m_markMappedSliceVal
  have m_countBuckets := countBuckets_meets (w := w) hw1
      (hpl.get (n := "c1s3b.countBuckets") (b := fun _ => countBuckets) (by first | mem_step | simp [l131S3BMod]))
  have m_prefixSumBuckets := prefixSumBuckets_meets (w := w) hw1 (hpl.get
      (n := "c1s3b.prefixSumBuckets") (b := fun _ => prefixSumBuckets) (by first | mem_step | simp [l131S3BMod]))
  have m_scatterBuckets := scatterBuckets_meets (w := w) hw1
      (hpl.get (n := "c1s3b.scatterBuckets") (b := fun _ => scatterBuckets) (by first | mem_step | simp [l131S3BMod]))
  have m_bucketByOwner := bucketByOwner_meets (w := w) (hpl.get (n := "c1s3b.bucketByOwner") (b :=
      fun idx => bucketByOwner (idx "c1s3b.countBuckets") (idx "c1s3b.prefixSumBuckets")
      (idx "c1s3b.scatterBuckets")) (by first | mem_step | simp [l131S3BMod])) m_countBuckets m_prefixSumBuckets
      m_scatterBuckets
  have m_collectCenterEdges := collectCenterEdges_meets (w := w) hw4 (hpl.get
      (n := "c1s3b.collectCenterEdges") (b := fun _ => collectCenterEdges) (by first | mem_step | simp [l131S3BMod]))
  have m_sphereEdgesPhase := sphereEdgesPhase_meets (w := w) (hpl.get
      (n := "c1s3b.sphereEdgesPhase") (b := fun idx => sphereEdgesPhase
      (idx "c1s3b.markCellsMappedVal") (idx "c1s3b.bucketByOwner") (idx "c1s3b.collectCenterEdges"))
      (by first | mem_step | simp [l131S3BMod])) m_markCellsMappedVal m_bucketByOwner m_collectCenterEdges
  have m_l131Phase3SphEdges := l131Phase3SphEdges_meets (w := w) (hpl.get
      (n := "c1s3b.l131Phase3SphEdges")
      (b := fun idx => l131Phase3SphEdges (idx "c1s3b.sphereEdgesPhase")) (by first | mem_step | simp [l131S3BMod]))
      m_sphereEdgesPhase
  have m_l131RunPhase3SphPE := l131RunPhase3SphPE_meets (w := w) (hpl.get
      (n := "c1s3b.l131RunPhase3SphPE") (b := fun idx => l131RunPhase3SphPE (idx "c1s3b.l131FillSphA1")
      (idx "c1s3b.l131FillSphA2") (idx "c1s3b.l131Phase3SphPEAlloc") (idx "c1s3b.l131Phase3SphPost")
      (idx "c1s3b.l131Phase3SphEdges")) (by first | mem_step | simp [l131S3BMod])) m_l131FillSphA1 m_l131FillSphA2
      m_l131Phase3SphPEAlloc m_l131Phase3SphPost m_l131Phase3SphEdges
  have m_l131FillSphV := l131FillSphV_meets (w := w)
      (hpl.get (n := "c1s3b.l131FillSphV") (b := fun _ => l131FillSphV) (by first | mem_step | simp [l131S3BMod]))
  have m_markSliceVal := markSliceVal_meets (w := w) hw1
      (hpl.get (n := "c1s3b.markSliceVal") (b := fun _ => markSliceVal) (by first | mem_step | simp [l131S3BMod]))
  have m_markCellsVal := markCellsVal_meets (w := w) hw2 (hpl.get (n := "c1s3b.markCellsVal")
      (b := fun idx => markCellsVal (idx "c1s3b.markSliceVal")) (by first | mem_step | simp [l131S3BMod])) m_markSliceVal
  have m_sphereMarkVerts := sphereMarkVerts_meets (w := w) (hpl.get (n := "c1s3b.sphereMarkVerts")
      (b := fun idx => sphereMarkVerts (idx "c1s3b.markSliceVal") (idx "c1s3b.markCellsVal"))
      (by first | mem_step | simp [l131S3BMod])) m_markSliceVal m_markCellsVal
  have m_collectCenterVerts := collectCenterVerts_meets (w := w) hw1 (hpl.get
      (n := "c1s3b.collectCenterVerts") (b := fun _ => collectCenterVerts) (by first | mem_step | simp [l131S3BMod]))
  have m_l131Phase3SphVerts := l131Phase3SphVerts_meets (w := w) (hpl.get
      (n := "c1s3b.l131Phase3SphVerts") (b := fun idx => l131Phase3SphVerts
      (idx "c1s3b.sphereMarkVerts") (idx "c1s3b.collectCenterVerts")) (by first | mem_step | simp [l131S3BMod]))
      m_sphereMarkVerts m_collectCenterVerts
  have m_l131RunPhase3SphV := l131RunPhase3SphV_meets (w := w) (hpl.get (n := "c1s3b.l131RunPhase3SphV")
      (b := fun idx => l131RunPhase3SphV (idx "c1s3b.l131FillSphV") (idx "c1s3b.l131Phase3SphVerts"))
      (by first | mem_step | simp [l131S3BMod])) m_l131FillSphV m_l131Phase3SphVerts
  have m_l131FillSphMC := l131FillSphMC_meets (w := w)
      (hpl.get (n := "c1s3b.l131FillSphMC") (b := fun _ => l131FillSphMC) (by first | mem_step | simp [l131S3BMod]))
  have m_l131FillSphOrd := l131FillSphOrd_meets (w := w)
      (hpl.get (n := "c1s3b.l131FillSphOrd") (b := fun _ => l131FillSphOrd) (by first | mem_step | simp [l131S3BMod]))
  have m_emitNodeMap := emitNodeMap_meets (w := w) hw1
      (hpl.get (n := "c1s3b.emitNodeMap") (b := fun _ => emitNodeMap) (by first | mem_step | simp [l131S3BMod]))
  have m_emitSlice := emitSlice_meets (w := w) hw1
      (hpl.get (n := "c1s3b.emitSlice") (b := fun _ => emitSlice) (by first | mem_step | simp [l131S3BMod]))
  have m_emitCell := emitCell_meets (w := w) hw1 (hpl.get (n := "c1s3b.emitCell")
      (b := fun idx => emitCell (idx "c1s3b.emitSlice")) (by first | mem_step | simp [l131S3BMod])) m_emitSlice
  have m_sphereEmitHead := sphereEmitHead_meets (w := w) (hpl.get (n := "c1s3b.sphereEmitHead")
      (b := fun idx => sphereEmitHead (idx "c1s3b.emitNodeMap") (idx "c1s3b.emitCell"))
      (by first | mem_step | simp [l131S3BMod])) m_emitNodeMap m_emitCell
  have m_emitSphOrdCells := emitSphOrdCells_meets (w := w) hw1 (hpl.get
      (n := "c1s3b.emitSphOrdCells") (b := fun idx => emitSphOrdCells (idx "c1s3b.emitCell"))
      (by first | mem_step | simp [l131S3BMod])) m_emitCell
  have m_l131Phase3SphEmit := l131Phase3SphEmit_meets (w := w) (hpl.get (n := "c1s3b.l131Phase3SphEmit")
      (b := fun idx => l131Phase3SphEmit (idx "c1s3b.sphereEmitHead") (idx "c1s3b.emitSphOrdCells"))
      (by first | mem_step | simp [l131S3BMod])) m_sphereEmitHead m_emitSphOrdCells
  have m_l131RunPhase3SphEmit := l131RunPhase3SphEmit_meets (w := w) (hpl.get
      (n := "c1s3b.l131RunPhase3SphEmit") (b := fun idx => l131RunPhase3SphEmit
      (idx "c1s3b.l131FillSphMC") (idx "c1s3b.l131FillSphOrd") (idx "c1s3b.l131Phase3SphEmit"))
      (by first | mem_step | simp [l131S3BMod])) m_l131FillSphMC m_l131FillSphOrd m_l131Phase3SphEmit
  have m_l131Stage3BHi := l131Stage3BHi_meets (w := w) (hpl.get (n := "c1s3b.l131Stage3BHi")
      (b := fun idx => l131Stage3BHi (idx "c1s3b.l131RunPhase3SphV") (idx "c1s3b.l131RunPhase3SphEmit"))
      (by first | mem_step | simp [l131S3BMod])) m_l131RunPhase3SphV m_l131RunPhase3SphEmit
  exact l131Stage3B_meets (w := w) (hpl.get (n := "c1s3b.l131Stage3B") (b := fun idx => l131Stage3B
      (idx "c1s3b.l131CalcCapR") (idx "c1s3b.l131RunPhase3SphPE") (idx "c1s3b.l131Stage3BHi"))
      (by first | mem_step | simp [l131S3BMod])) m_l131CalcCapR m_l131RunPhase3SphPE m_l131Stage3BHi

end

end MinorDecomp.Wall
