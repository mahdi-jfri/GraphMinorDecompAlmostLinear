module

public import MinorDecomp.Wall.L131CylAlgo
public import MinorDecomp.Wall.L131CylMasksProcs
public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Nest.BandAlgoRectMain
import MinorDecomp.Wall.L131CylMasks
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Module Assembly for the Cylinder-Words Program of Lemma 13.1 (`L131CylModule`)

Packages the top-level driver `l131Cyl`, table builder `l131CylTables`, cycle-mask driver
`l131CylMasks`, cylinder emitter `l131CylEmit`, all of their helper procedures, and `bandRectMod`
(providing `rectRefineCell`, `markCycleFlags`, `traceSideScan`) into a single parameter-free
deterministic Word-RAM `Module String` (`l131CylMod`) with entry `"l131Cyl"` meeting `l131CylSpec w`
(`L131CylSpec.lean`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Module Definition and Static Properties -/

@[expose] public section

/-- The cylinder-words procedures outside `bandRectMod`: entry `"l131Cyl"`, driver helpers,
`l131CylTables` and callees, `l131CylEmit` and callees, and `l131CylMasks` and callees. -/
def l131CylOwnMod : Module String :=
  ⟨[("l131Cyl", fun idx => l131Cyl
      (idx "c1cyl.rendLen") (idx "c1cyl.pairLen") (idx "c1cyl.tables")
      (idx "c1cyl.masks") (idx "c1cyl.emit") (idx "c1cyl.zeroBlock")),
    ("c1cyl.pairLen", fun _ => l131PairEncLen),
    ("c1cyl.zeroBlock", fun _ => l131ZeroBlock),
    -- Table builder (`l131CylTables`) and callees
    ("c1cyl.unpackMap", fun _ => l131UnpackMap),
    ("c1cyl.storePort", fun _ => l131StorePortCode),
    ("c1cyl.copySlice", fun _ => l131CopySlice),
    ("c1cyl.markEdges", fun _ => l131MarkEdges),
    ("c1cyl.unpackOneCell", fun idx => l131UnpackOneCell
      (idx "c1cyl.storePort") (idx "c1cyl.copySlice") (idx "c1cyl.markEdges")),
    ("c1cyl.unpackCells", fun idx => l131UnpackCells (idx "c1cyl.unpackOneCell")),
    ("c1cyl.refineBase", fun idx => l131RefineWithBase (idx "br.refineCell")),
    ("c1cyl.tables", fun idx => l131CylTables
      (idx "c1cyl.unpackMap") (idx "c1cyl.unpackCells") (idx "c1cyl.refineBase")),
    -- Cylinder emitter (`l131CylEmit`) and callees
    ("c1cyl.rendLen", fun _ => l131RendLen),
    ("c1cyl.emitCopy", fun _ => l131EmitCopy),
    ("c1cyl.emitMap", fun _ => l131EmitNodeMapCodes),
    ("c1cyl.emitShrunk", fun _ => l131EmitShrunk),
    ("c1cyl.parts04", fun idx => l131EmitParts0to4 (idx "c1cyl.emitCopy") (idx "c1cyl.emitMap")),
    ("c1cyl.parts58", fun idx => l131EmitParts5to8 (idx "c1cyl.emitShrunk")),
    ("c1cyl.pairField", fun idx => l131EmitPairItemsField (idx "c1cyl.emitCopy")),
    ("c1cyl.emitMasks", fun idx => l131EmitMasks (idx "c1cyl.emitCopy")),
    ("c1cyl.lookupChord", fun _ => lookupChord),
    ("c1cyl.cellChordsRow", fun idx => l131EmitCellChordsRow (idx "c1cyl.lookupChord")),
    ("c1cyl.cellChords", fun idx => l131EmitCellChords (idx "c1cyl.cellChordsRow")),
    ("c1cyl.chords", fun idx => l131EmitChords (idx "c1cyl.cellChords")),
    ("c1cyl.emit", fun idx => l131CylEmit
      (idx "c1cyl.rendLen") (idx "c1cyl.parts04") (idx "c1cyl.parts58")
      (idx "c1cyl.pairField") (idx "c1cyl.emitMasks") (idx "c1cyl.chords")),
    -- Cycle-mask driver (`l131CylMasks`) and callees
    ("c1cyl.ringStarts", fun _ => l131RingStarts),
    ("c1cyl.collectPos", fun _ => collectNodePositions),
    ("c1cyl.traceGndStep", fun idx => traceGroundedStep (idx "c1cyl.lookupChord")),
    ("c1cyl.traceGndCycle", fun idx => traceGroundedCycle
      (idx "c1cyl.collectPos") (idx "c1cyl.traceGndStep")),
    ("c1cyl.traceGndDesc", fun idx => traceGndFromDesc (idx "c1cyl.traceGndCycle")),
    ("c1cyl.maskRow", fun _ => l131MaskRowP),
    ("c1cyl.masks", fun idx => l131CylMasks
      (idx "c1cyl.ringStarts") (idx "c1cyl.traceGndDesc") (idx "br.markCycleFlags")
      (idx "br.traceSideScan") (idx "c1cyl.maskRow"))]⟩

/-- Linked cylinder-words module: `l131CylOwnMod` linked with `bandRectMod`. -/
def l131CylMod : Module String :=
  ⟨linkProcs [l131CylOwnMod, bandRectMod]⟩

/-- Explicit list of procedure names in `l131CylMod`. -/
def l131CylNames : List String :=
  ["l131Cyl", "c1cyl.pairLen", "c1cyl.zeroBlock",
   "c1cyl.unpackMap", "c1cyl.storePort", "c1cyl.copySlice", "c1cyl.markEdges",
   "c1cyl.unpackOneCell", "c1cyl.unpackCells", "c1cyl.refineBase", "c1cyl.tables",
   "c1cyl.rendLen", "c1cyl.emitCopy", "c1cyl.emitMap", "c1cyl.emitShrunk",
   "c1cyl.parts04", "c1cyl.parts58", "c1cyl.pairField", "c1cyl.emitMasks",
   "c1cyl.lookupChord", "c1cyl.cellChordsRow", "c1cyl.cellChords", "c1cyl.chords",
   "c1cyl.emit",
   "c1cyl.ringStarts", "c1cyl.collectPos", "c1cyl.traceGndStep",
   "c1cyl.traceGndCycle", "c1cyl.traceGndDesc", "c1cyl.maskRow", "c1cyl.masks"] ++
  bandRectMod.names

end

public section

theorem l131CylMod_names : l131CylMod.names = l131CylNames := by
  simp only [l131CylMod, l131CylNames, l131CylOwnMod, Module.names, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  rfl

theorem l131CylMod_names_nodup : l131CylMod.names.Nodup := by
  rw [l131CylMod_names]
  fast_names_nodup

theorem l131CylOwnMod_noRand : l131CylOwnMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

theorem l131CylMod_noRand : l131CylMod.NoRand := by
  intro q hq idx
  simp only [l131CylMod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hq
  rcases hq with hq | hq
  · exact l131CylOwnMod_noRand q hq idx
  · exact bandRectMod_noRand q hq idx

theorem l131CylMod_placed {p : Program} {idx : String → ℕ} (hpl : l131CylMod.Placed p idx) :
    l131CylOwnMod.Placed p idx ∧ bandRectMod.Placed p idx :=
  ⟨fun n b hq => hpl n b (by first | mem_step | simp [l131CylMod, linkProcs, hq]),
   fun n b hq => hpl n b (by first | mem_step | simp [l131CylMod, linkProcs, hq])⟩

/-! ## 2. Correctness of Placed Sub-Modules and Top-Level Entry -/

/-- All five callees of `l131CylMasks` (`l131RingStarts`, `traceGndFromDesc`, `markCycleFlags`,
`traceSideScan`, `l131MaskRowP`) are placed and verified inside `l131CylMod` whenever `16 < 2 ^ w`.
-/
theorem l131CylMod_maskCallees_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw16 : 16 < 2 ^ w) (hpl : l131CylMod.Placed p idx) :
    Meets w p (idx "c1cyl.ringStarts")
      ((l131RingStartsSpec w).withCost fun Cs _ => l131RingStartsCost (encodeCycles Cs).length) ∧
    Meets w p (idx "c1cyl.traceGndDesc")
      ((traceGndFromDescSpec w).withCost fun s _ => traceGndFromDescCost s.cV.length) ∧
    Meets w p (idx "br.markCycleFlags")
      ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length) ∧
    Meets w p (idx "br.traceSideScan")
      ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1) ∧
    Meets w p (idx "c1cyl.maskRow")
      ((l131MaskRowSpec w).withCost fun x _ => l131MaskRowCost x.S.graph.m) := by
  have ⟨hOwn, hBR⟩ := l131CylMod_placed hpl
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hRS := l131RingStarts_meets (w := w)
    (hOwn.get (n := "c1cyl.ringStarts") (by simp [l131CylOwnMod]; rfl))
  have hLk := lookupChord_meets (w := w) hw16
    (hOwn.get (n := "c1cyl.lookupChord") (by simp [l131CylOwnMod]; rfl))
  have hCol := collectNodePositions_meets (w := w) hw1
    (hOwn.get (n := "c1cyl.collectPos") (by simp [l131CylOwnMod]; rfl))
  have hStep := traceGroundedStep_meets (w := w) hw1
    (hOwn.get (n := "c1cyl.traceGndStep") (by simp [l131CylOwnMod]; rfl)) hLk
  have hCyc := traceGroundedCycle_meets (w := w) hw1
    (hOwn.get (n := "c1cyl.traceGndCycle") (by simp [l131CylOwnMod]; rfl)) hCol hStep
  have hDesc := traceGndFromDesc_meets (w := w)
    (hOwn.get (n := "c1cyl.traceGndDesc") (by simp [l131CylOwnMod]; rfl)) hCyc
  have hMark := markCycleFlags_meets (w := w) hw2
    (hBR.get (n := "br.markCycleFlags") (by simp [bandRectMod]; rfl))
  have hRelax := traceRelaxFlag_meets (w := w) hw1
    (hBR.get (n := "br.traceRelaxFlag") (by simp [bandRectMod]; rfl))
  have hScan := traceSideScan_meets (w := w) hw1
    (hBR.get (n := "br.traceSideScan") (by simp [bandRectMod]; rfl)) hRelax
  have hRow := l131MaskRowP_meets (w := w)
    (hOwn.get (n := "c1cyl.maskRow") (by simp [l131CylOwnMod]; rfl))
  exact ⟨hRS, hDesc, hMark, hScan, hRow⟩

/-- Entry `"l131Cyl"` of `l131CylMod` meets `l131CylSpec w` at every word size `w`. -/
theorem l131CylMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l131CylMod.Placed p idx) :
    Meets w p (idx "l131Cyl") (l131CylSpec w) := by
  have ⟨hOwn, hBR⟩ := l131CylMod_placed hpl
  by_cases hw16 : 16 < 2 ^ w
  · -- Table builder (`l131CylTables`)
    have hUnpackMap := l131UnpackMap_meets (w := w)
      (hOwn.get (n := "c1cyl.unpackMap") (by simp [l131CylOwnMod]; rfl))
    have hStorePort := l131StorePortCode_meets (w := w)
      (hOwn.get (n := "c1cyl.storePort") (by simp [l131CylOwnMod]; rfl))
    have hCopySlice := l131CopySlice_meets (w := w)
      (hOwn.get (n := "c1cyl.copySlice") (by simp [l131CylOwnMod]; rfl))
    have hMarkEdges := l131MarkEdges_meets (w := w)
      (hOwn.get (n := "c1cyl.markEdges") (by simp [l131CylOwnMod]; rfl))
    have hUnpackOne := l131UnpackOneCell_meets (w := w)
      (hOwn.get (n := "c1cyl.unpackOneCell") (by simp [l131CylOwnMod]; rfl))
      hStorePort hCopySlice hMarkEdges
    have hUnpackCells := l131UnpackCells_meets (w := w)
      (hOwn.get (n := "c1cyl.unpackCells") (by simp [l131CylOwnMod]; rfl)) hUnpackOne
    have hAdd := pcAddEdge_meets (w := w)
      (hBR.get (n := "br.pcAddEdge") (by simp [bandRectMod]; rfl))
    have hStep := rectScanStep_meets (w := w)
      (hBR.get (n := "br.scanStep") (by simp [bandRectMod]; rfl))
    have hScan := rectScanCell_meets (w := w)
      (hBR.get (n := "br.scanCell") (by simp [bandRectMod]; rfl)) hStep
    have hRefCell := rectRefineCell_meets (w := w)
      (hBR.get (n := "br.refineCell") (by simp [bandRectMod]; rfl)) hScan hAdd
    have hRefBase := l131RefineWithBase_meets (w := w)
      (hOwn.get (n := "c1cyl.refineBase") (by simp [l131CylOwnMod]; rfl)) hRefCell
    have hTables := l131CylTables_meets (w := w)
      (hOwn.get (n := "c1cyl.tables") (by simp [l131CylOwnMod]; rfl))
      hUnpackMap hUnpackCells hRefBase
    -- Cycle-mask driver (`l131CylMasks`)
    obtain ⟨hRS, hDesc, hMark, hSideScan, hMaskRow⟩ := l131CylMod_maskCallees_meets hw16 hpl
    have hMasks := l131CylMasks_meets (w := w)
      (hOwn.get (n := "c1cyl.masks") (by simp [l131CylOwnMod]; rfl))
      hRS hDesc hMark hSideScan hMaskRow
    -- Cylinder emitter (`l131CylEmit`)
    have hRendLen := l131RendLen_meets (w := w)
      (hOwn.get (n := "c1cyl.rendLen") (by simp [l131CylOwnMod]; rfl))
    have hEmitCopy := l131EmitCopy_meets (w := w)
      (hOwn.get (n := "c1cyl.emitCopy") (by simp [l131CylOwnMod]; rfl))
    have hEmitMap := l131EmitNodeMapCodes_meets (w := w)
      (hOwn.get (n := "c1cyl.emitMap") (by simp [l131CylOwnMod]; rfl))
    have hEmitShrunk := l131EmitShrunk_meets (w := w)
      (hOwn.get (n := "c1cyl.emitShrunk") (by simp [l131CylOwnMod]; rfl))
    have hParts04 := l131EmitParts0to4_meets (w := w)
      (hOwn.get (n := "c1cyl.parts04") (by simp [l131CylOwnMod]; rfl)) hEmitCopy hEmitMap
    have hParts58 := l131EmitParts5to8_meets (w := w)
      (hOwn.get (n := "c1cyl.parts58") (by simp [l131CylOwnMod]; rfl)) hEmitShrunk
    have hPairField := l131EmitPairItemsField_meets (w := w)
      (hOwn.get (n := "c1cyl.pairField") (by simp [l131CylOwnMod]; rfl)) hEmitCopy
    have hEmitMasks := l131EmitMasks_meets (w := w)
      (hOwn.get (n := "c1cyl.emitMasks") (by simp [l131CylOwnMod]; rfl)) hEmitCopy
    have hLk := lookupChord_meets (w := w) hw16
      (hOwn.get (n := "c1cyl.lookupChord") (by simp [l131CylOwnMod]; rfl))
    have hRow := l131EmitCellChordsRow_meets (w := w)
      (hOwn.get (n := "c1cyl.cellChordsRow") (by simp [l131CylOwnMod]; rfl)) hLk
    have hCellCh := l131EmitCellChords_meets (w := w)
      (hOwn.get (n := "c1cyl.cellChords") (by simp [l131CylOwnMod]; rfl)) hRow
    have hChords := l131EmitChords_meets (w := w)
      (hOwn.get (n := "c1cyl.chords") (by simp [l131CylOwnMod]; rfl)) hCellCh
    have hEmit := l131CylEmit_meets (w := w)
      (hOwn.get (n := "c1cyl.emit") (by simp [l131CylOwnMod]; rfl))
      hRendLen hParts04 hParts58 hPairField hEmitMasks hChords
    -- Driver helpers and top-level `l131Cyl`
    have hPairLen := l131PairEncLen_meets (w := w)
      (hOwn.get (n := "c1cyl.pairLen") (by simp [l131CylOwnMod]; rfl))
    have hZero := l131ZeroBlock_meets (w := w)
      (hOwn.get (n := "c1cyl.zeroBlock") (by simp [l131CylOwnMod]; rfl))
    exact l131Cyl_meets (w := w)
      (hOwn.get (n := "l131Cyl") (by simp [l131CylOwnMod]; rfl))
      hRendLen hPairLen hTables hMasks hEmit hZero
  · -- Vacuous when `2 ^ w ≤ 16`, since `l131CylSpace x ≥ 200`
    have hproc := hOwn.get (n := "l131Cyl") (by simp [l131CylOwnMod]; rfl)
    sep_enter x with _ _ _ _ hbuf
    have h200 : 200 ≤ l131CylSpace x := by
      dsimp only [l131CylSpace]
      have h1 : 1 ≤ (x.σ + 1) * (l131CylLen x + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have h2 : 200 * (x.σ + 1) * (l131CylLen x + 1) = 200 * ((x.σ + 1) * (l131CylLen x + 1)) :=
        Nat.mul_assoc ..
      wr_omega
    wr_omega

end

end MinorDecomp.Wall
