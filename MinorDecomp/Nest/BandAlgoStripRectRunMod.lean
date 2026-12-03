/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunTop
public import MinorDecomp.Nest.BandAlgoRectMain
public import MinorDecomp.Nest.BandAlgoGlueRefineFilter
public import MinorDecomp.Nest.BandAlgoGlueStripDecode
public import MinorDecomp.Nest.BandAlgoRefineMapRun

/-!
# The module of `bandStripRect`

`bandStripRectMod` holds `bandStripRect`, its phases, and the small procedures that they call.
The phases also call procedures of other modules: the boundary cycle corners, the boundary cycle
fold, the trace of a path and the cut of a rectangle of `bandRectMod`, and the decoding of the strip
(`"lcDecodeStrip"`), the reading of the cells (`"lcReadCells"`), the refinement of the boundary
cycle map (`"bandRefineMap"`) and the filter of the cells (`"lcFilterRectCells"`). The theorem
`bandStripRectMod_meets` takes `bandRectMod` placed, and the specs of the other four.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- **The module of `bandStripRect`**, with the entry `"bandStripRect"`. -/
def bandStripRectMod : Module String :=
  ⟨[("bandStripRect", fun idx => bandStripRect (idx "bsr.txLen") (idx "bsr.unit")
      (idx "bsr.countNz") (idx "bsr.decode") (idx "bsr.map") (idx "bsr.rails") (idx "bsr.cut")
      (idx "bsr.filter") (idx "bsr.desc")),
    ("bsr.txLen", fun _ => bandRectTxLen),
    ("bsr.cellsLen", fun _ => bandRectCellsLen),
    ("bsr.unit", fun idx => bandStripRectUnit (idx "bsr.cellsLen")),
    ("bsr.countNz", fun _ => bandRectCountNz),
    ("bsr.mapIdxSlice", fun _ => cropMapIdxSlice),
    ("bsr.findIdx", fun _ => cropFindIdx),
    ("bsr.decode", fun idx => bandStripRectDecode (idx "lcDecodeStrip") (idx "bsr.mapIdxSlice")),
    ("bsr.unpackMap", fun _ => lcUnpackMap),
    ("bsr.dict", fun _ => pcDict),
    ("bsr.map", fun idx => bandStripRectMap (idx "bsr.unpackMap") (idx "bsr.dict")
      (idx "br.pcCorners") (idx "br.pcRimFold") (idx "lcReadCells") (idx "bandRefineMap")),
    ("bsr.copy", fun _ => bandCopy),
    ("bsr.rails", fun idx => bandStripRectRails (idx "bsr.txLen") (idx "bsr.copy")
      (idx "bandTraceRail")),
    ("bsr.relabelLabN", fun _ => lcRelabelLabN),
    ("bsr.cutA", fun idx => bandStripRectCutA (idx "bandCutRect")),
    ("bsr.cutPick", fun idx => bandStripRectCutPick (idx "bsr.findIdx")),
    ("bsr.cut", fun idx => bandStripRectCut (idx "bsr.cutA") (idx "bsr.mapIdxSlice")
      (idx "bsr.relabelLabN") (idx "bsr.cutPick")),
    ("bsr.filter", fun idx => bandStripRectFilter (idx "lcFilterRectCells")),
    ("bsr.desc", fun _ => bandStripRectDesc)]⟩

end

public theorem bandStripRectMod_noRand : bandStripRectMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **The rectangle of a strip.** When `bandStripRectMod` and `bandRectMod` are placed in a
program `p`, and the decoding, the reading of the cells, the refinement and the filter meet their
specs, `"bandStripRect"` meets `bandStripRectSpec` with cost `bandStripRectCost`, which is linear
in the size of the input. -/
public theorem bandStripRectMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : bandStripRectMod.Placed p idx) (hRect : bandRectMod.Placed p idx)
    (hDec : Meets w p (idx "lcDecodeStrip")
      ((lcDecodeStripSpec w).withCost fun x _ => lcDecodeStripCost x))
    (hRC : Meets w p (idx "lcReadCells") ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length))
    (hRM : Meets w p (idx "bandRefineMap")
      ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x))
    (hFl : Meets w p (idx "lcFilterRectCells")
      ((lcFilterRectCellsSpec w).withCost fun x _ => lcFilterRectCellsCost x)) :
    Meets w p (idx "bandStripRect")
      ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  -- The procedures of `bandRectMod`.
  have hPer := pcPeriod_meets (w := w) (hRect.get (n := "br.pcPeriod") (by simp [bandRectMod]; rfl))
  have hKey := pcKey_meets (w := w) (hRect.get (n := "br.pcKey") (by simp [bandRectMod]; rfl))
  have hStp := pcStep_meets (w := w) (hRect.get (n := "br.pcStep") (by simp [bandRectMod]; rfl))
  have hChn := pcChain_meets (w := w) (hRect.get (n := "br.pcChain") (by simp [bandRectMod]; rfl))
  have hScn := pcScan_meets (w := w) (hRect.get (n := "br.pcScan") (by simp [bandRectMod]; rfl))
    hKey hStp hChn
  have hCor := pcCorners_meets (w := w)
    (hRect.get (n := "br.pcCorners") (by simp [bandRectMod]; rfl)) hPer hScn
  have hAdd := pcAddEdge_meets (w := w)
    (hRect.get (n := "br.pcAddEdge") (by simp [bandRectMod]; rfl))
  have hRim := pcRimFold_meets (w := w)
    (hRect.get (n := "br.pcRimFold") (by simp [bandRectMod]; rfl)) hAdd
  have hTr := bandRectMod_trace_meets (w := w) hRect
  have hCut := bandRectMod_cut_meets hw2 hRect
  -- The small procedures of this module.
  have hTx := bandRectTxLen_meets (w := w)
    (hpl.get (n := "bsr.txLen") (by simp [bandStripRectMod]; rfl))
  have hCL := bandRectCellsLen_meets (w := w)
    (hpl.get (n := "bsr.cellsLen") (by simp [bandStripRectMod]; rfl))
  have hCN := bandRectCountNz_meets (w := w)
    (hpl.get (n := "bsr.countNz") (by simp [bandStripRectMod]; rfl))
  have hMS := cropMapIdxSlice_meets hw1
    (hpl.get (n := "bsr.mapIdxSlice") (by simp [bandStripRectMod]; rfl))
  have hFI := cropFindIdx_meets hw1
    (hpl.get (n := "bsr.findIdx") (by simp [bandStripRectMod]; rfl))
  have hUM := lcUnpackMap_meets (w := w)
    (hpl.get (n := "bsr.unpackMap") (by simp [bandStripRectMod]; rfl))
  have hDi := pcDict_meets (w := w)
    (hpl.get (n := "bsr.dict") (by simp [bandStripRectMod]; rfl))
  have hCp := bandCopy_meets (w := w)
    (hpl.get (n := "bsr.copy") (by simp [bandStripRectMod]; rfl))
  have hRL := lcRelabelLabN_meets (w := w)
    (hpl.get (n := "bsr.relabelLabN") (by simp [bandStripRectMod]; rfl))
  -- The phases.
  have hU := bandStripRectUnit_meets (hpl.get (n := "bsr.unit") (by simp [bandStripRectMod]; rfl))
    hCL
  have hD := bandStripRectDecode_meets
    (hpl.get (n := "bsr.decode") (by simp [bandStripRectMod]; rfl)) hDec hMS
  have hM := bandStripRectMap_meets
    (hpl.get (n := "bsr.map") (by simp [bandStripRectMod]; rfl)) hUM hDi hCor hRim hRC hRM
  have hR := bandStripRectRails_meets
    (hpl.get (n := "bsr.rails") (by simp [bandStripRectMod]; rfl)) hTx hCp hTr
  have hA := bandStripRectCutA_meets
    (hpl.get (n := "bsr.cutA") (by simp [bandStripRectMod]; rfl)) hCut
  have hPk := bandStripRectCutPick_meets
    (hpl.get (n := "bsr.cutPick") (by simp [bandStripRectMod]; rfl)) hFI
  have hK := bandStripRectCut_meets
    (hpl.get (n := "bsr.cut") (by simp [bandStripRectMod]; rfl)) hA hMS hRL hPk
  have hF := bandStripRectFilter_meets
    (hpl.get (n := "bsr.filter") (by simp [bandStripRectMod]; rfl)) hFl
  have hE := bandStripRectDesc_meets (w := w)
    (hpl.get (n := "bsr.desc") (by simp [bandStripRectMod]; rfl))
  exact bandStripRect_meets
    (hpl.get (n := "bandStripRect") (by simp [bandStripRectMod]; rfl)) hTx hU hCN hD hM hR hK hF hE

end MinorDecomp
