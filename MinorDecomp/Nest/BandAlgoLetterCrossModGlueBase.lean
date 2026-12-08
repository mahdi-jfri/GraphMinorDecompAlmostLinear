/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRefineMapRun
public import MinorDecomp.Nest.BandAlgoGluePlanarSphere
public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoRectMain
import all MinorDecomp.Nest.BandAlgoGlueChordTab
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Base Glue Sub-Module for the Crosscap Letter Program (`lcGlueBaseMod`)

Packages the 33 base glue procedures used by Stages (a)–(c), `bandRefineMap`, and the sphere-word
packer `lpPackSphereWords` (used by `letterChildCylCross`):

- map/cell/alignment/crop/outer/refine glue (`BandAlgoGlueMap`, `BandAlgoGlueCells`,
  `BandAlgoGlueChordTab`, `BandAlgoGlueAlign`, `BandAlgoGlueCrop`, `BandAlgoGlueOuter`,
  `BandAlgoGlueRefine`);
- shared map-refinement driver `bandRefineMap` (`BandAlgoRefineMapRun`);
- sphere-word encoding glue (`lcEmitCell`, `lpEmitEncPart`, `lpEmitEncCsr`, `lpEmitEncFixed`,
  `lpChordLookup10Proc`, `lpEmitRefRow`, `lpEmitRefWords`, `lpEmitEnc3`, `lpEmitSphereCells`,
  `lpEmitSphereRefs`, `lpPackSphereWords`).

Proves `lcGlueBaseMod_noRand` and the
per-entry `_meets` theorems in every placement of `lcGlueBaseMod` alongside `bandCropMod`,
`bandLayersMod`, and `bandRectMod`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module containing the 33 base glue procedures for Stages (a)–(c),
`bandRefineMap`, and `lpPackSphereWords`. -/
def lcGlueBaseMod : Module String :=
  ⟨[("lcUnpackMap", fun _ => lcUnpackMap),
    ("lcNodeMask", fun _ => lcNodeMask),
    ("lcSetSlice", fun _ => lcSetSlice),
    ("lcEdgeCellTab", fun idx => lcEdgeCellTab (idx "lcSetSlice")),
    ("lcRelabelLabN", fun _ => lcRelabelLabN),
    ("lcReadCells", fun idx => lcReadCells (idx "bl.copyOff")),
    ("lcPortCode", fun _ => lcPortCode),
    ("lcPortCodes", fun idx => lcPortCodes (idx "lcPortCode")),
    ("lcReadOr0", fun _ => lcReadOr0),
    ("lcCylChordTab", fun idx => lcCylChordTab (idx "lcReadOr0")),
    ("lcSelectShrunk", fun _ => lcSelectShrunk),
    ("lcFlagLabels", fun _ => lcFlagLabels),
    ("lcDirCycle", fun _ => lcDirCycle),
    ("lcOrientAlign", fun idx => lcOrientAlign
      (idx "bc.findIdx") (idx "bc.rotateCopy") (idx "lcDirCycle")
      (idx "bc.alignCycleBySide") (idx "lcFlagLabels")),
    ("lcInnerVertMask", fun idx => lcInnerVertMask
      (idx "bl.markSlice") (idx "bl.markSideCells") (idx "bl.markFlagLabs")),
    ("lcMapSliceOff", fun _ => lcMapSliceOff),
    ("lcPackCropTx", fun idx => lcPackCropTx (idx "lcMapSliceOff")),
    ("lcCopyCsrItem", fun idx => lcCopyCsrItem (idx "bl.copyOff")),
    ("lcFilterOuterCells", fun idx => lcFilterOuterCells (idx "lcCopyCsrItem")),
    ("lcWrite10", fun _ => lcWrite10),
    ("lcRefineTabs", fun idx => lcRefineTabs (idx "lcWrite10")),
    ("bandRefineMap", fun idx => bandRefineMap
      (idx "bl.copyOff") (idx "lcPortCodes") (idx "bandRefineCells")
      (idx "lcRefineTabs") (idx "lcNodeMask") (idx "lcEdgeCellTab")),
    ("lcEmitCell", fun idx => lcEmitCell (idx "bl.copyOff")),
    ("lpEmitEncPart", fun idx => lpEmitEncPart (idx "bl.copyOff")),
    ("lpEmitEncCsr", fun idx => lpEmitEncCsr (idx "lpEmitEncPart")),
    ("lpEmitEncFixed", fun idx => lpEmitEncFixed (idx "lpEmitEncPart")),
    ("lpChordLookup10Proc", fun _ => lpChordLookup10Proc),
    ("lpEmitRefRow", fun idx => lpEmitRefRow (idx "lpChordLookup10Proc")),
    ("lpEmitRefWords", fun idx => lpEmitRefWords (idx "lpEmitRefRow")),
    ("lpEmitEnc3", fun _ => lpEmitEnc3),
    ("lpEmitSphereCells", fun idx => lpEmitSphereCells (idx "lcEmitCell")),
    ("lpEmitSphereRefs", fun idx => lpEmitSphereRefs (idx "lpEmitRefWords")),
    ("lpPackSphereWords", fun idx => lpPackSphereWords
      (idx "lpEmitEncPart") (idx "lpEmitEnc3") (idx "lpEmitSphereCells")
      (idx "lpEmitSphereRefs") (idx "lpEmitEncCsr"))]⟩

/-- Procedure names of `lcGlueBaseMod`. -/
def lcGlueBaseModNames : List String :=
  ["lcUnpackMap", "lcNodeMask", "lcSetSlice", "lcEdgeCellTab", "lcRelabelLabN",
   "lcReadCells", "lcPortCode", "lcPortCodes", "lcReadOr0", "lcCylChordTab", "lcSelectShrunk",
   "lcFlagLabels", "lcDirCycle", "lcOrientAlign", "lcInnerVertMask", "lcMapSliceOff",
   "lcPackCropTx", "lcCopyCsrItem", "lcFilterOuterCells", "lcWrite10", "lcRefineTabs",
   "bandRefineMap", "lcEmitCell", "lpEmitEncPart", "lpEmitEncCsr", "lpEmitEncFixed",
   "lpChordLookup10Proc", "lpEmitRefRow", "lpEmitRefWords", "lpEmitEnc3",
   "lpEmitSphereCells", "lpEmitSphereRefs", "lpPackSphereWords"]

end

public theorem lcGlueBaseMod_noRand : lcGlueBaseMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## Entry Verification Theorems for `lcGlueBaseMod` -/

public section

theorem lcGlueBaseMod_unpackMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcUnpackMap") ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F) :=
  lcUnpackMap_meets (get_proc hpl "lcUnpackMap")

theorem lcGlueBaseMod_nodeMask_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcNodeMask") ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F) :=
  lcNodeMask_meets (get_proc hpl "lcNodeMask")

theorem lcGlueBaseMod_setSlice_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcSetSlice") ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30) :=
  lcSetSlice_meets (get_proc hpl "lcSetSlice")

theorem lcGlueBaseMod_edgeCellTab_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcEdgeCellTab") ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length) :=
  lcEdgeCellTab_meets (get_proc hpl "lcEdgeCellTab")
    (lcGlueBaseMod_setSlice_meets hpl)

theorem lcGlueBaseMod_readCells_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcReadCells") ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length) :=
  lcReadCells_meets (get_proc hpl "lcReadCells")
    (layerCopyOff_meets (get_proc hBL "bl.copyOff"))

theorem lcGlueBaseMod_portCodes_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcPortCodes") ((lcPortCodesSpec w).withCost fun x _ =>
      lcPortCodesCost x.1.length) :=
  lcPortCodes_meets (get_proc hpl "lcPortCodes")
    (lcPortCode_meets (get_proc hpl "lcPortCode"))

theorem lcGlueBaseMod_cylChordTab_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcCylChordTab") ((lcCylChordTabSpec w).withCost fun x _ =>
      lcCylChordTabCost x.cells.length) :=
  lcCylChordTab_meets (get_proc hpl "lcCylChordTab")
    (lcReadOr0_meets (get_proc hpl "lcReadOr0"))

theorem lcGlueBaseMod_selectShrunk_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcSelectShrunk") ((lcSelectShrunkSpec w).withCost fun x _ =>
      lcSelectShrunkCost x.2) :=
  lcSelectShrunk_meets (get_proc hpl "lcSelectShrunk")

theorem lcGlueBaseMod_flagLabels_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcFlagLabels") ((lcFlagLabelsSpec w).withCost fun x _ =>
      lcFlagLabelsCost x.2.2.length) :=
  lcFlagLabels_meets (get_proc hpl "lcFlagLabels")

theorem lcGlueBaseMod_orientAlign_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : lcGlueBaseMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcOrientAlign") ((lcOrientAlignSpec w).withCost fun x _ =>
      lcOrientAlignCost x.Ω.length x.C.length) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  exact lcOrientAlign_meets (get_proc hpl "lcOrientAlign")
    (cropFindIdx_meets hw1 (get_proc hBC "bc.findIdx"))
    (cropRotateCopy_meets hw1 (get_proc hBC "bc.rotateCopy"))
    (lcDirCycle_meets (get_proc hpl "lcDirCycle"))
    (alignCycleBySide_meets hw2 (get_proc hBC "bc.alignCycleBySide"))
    (lcGlueBaseMod_flagLabels_meets hpl)

theorem lcGlueBaseMod_innerVertMask_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcInnerVertMask") ((lcInnerVertMaskSpec w).withCost fun x _ =>
      lcInnerVertMaskCost x) := by
  have hms := layerMarkSlice_meets (w := w)
    (get_proc hBL "bl.markSlice")
  have hsc := layerMarkSideCells_meets
    (get_proc hBL "bl.markSideCells") hms
  have hfl := layerMarkFlagLabs_meets (w := w)
    (get_proc hBL "bl.markFlagLabs")
  exact lcInnerVertMask_meets (get_proc hpl "lcInnerVertMask")
    hms hsc hfl

theorem lcGlueBaseMod_mapSliceOff_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcMapSliceOff") ((lcMapSliceOffSpec w).withCost fun x _ =>
      50 * x.len + 20) :=
  lcMapSliceOff_meets (get_proc hpl "lcMapSliceOff")

theorem lcGlueBaseMod_packCropTx_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcPackCropTx") ((lcPackCropTxSpec w).withCost fun x _ =>
      lcPackCropTxCost x) :=
  lcPackCropTx_meets (get_proc hpl "lcPackCropTx")
    (lcGlueBaseMod_mapSliceOff_meets hpl)

theorem lcGlueBaseMod_copyCsrItem_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcCopyCsrItem") ((lcCopyCsrItemSpec w).withCost fun x _ =>
      45 * (x.xss.getD x.i []).length + 60) :=
  lcCopyCsrItem_meets (get_proc hpl "lcCopyCsrItem")
    (layerCopyOff_meets (get_proc hBL "bl.copyOff"))

theorem lcGlueBaseMod_filterOuterCells_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcFilterOuterCells") ((lcFilterOuterCellsSpec w).withCost fun x _ =>
      lcFilterOuterCellsCost x) :=
  lcFilterOuterCells_meets (get_proc hpl "lcFilterOuterCells")
    (lcGlueBaseMod_copyCsrItem_meets hpl hBL)

theorem lcGlueBaseMod_write10_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcWrite10") ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost) :=
  lcWrite10_meets (get_proc hpl "lcWrite10")

theorem lcGlueBaseMod_refineTabs_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) :
    Meets w p (idx "lcRefineTabs") ((lcRefineTabsSpec w).withCost fun x _ =>
      lcRefineTabsCost x.cells.length) :=
  lcRefineTabs_meets (get_proc hpl "lcRefineTabs")
    (lcGlueBaseMod_write10_meets hpl)

theorem lcGlueBaseMod_bandRefineMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "bandRefineMap") ((bandRefineMapSpec w).withCost fun x _ =>
      bandRefineMapCost x) :=
  bandRefineMap_meets (get_proc hpl "bandRefineMap")
    (layerCopyOff_meets (get_proc hBL "bl.copyOff"))
    (lcGlueBaseMod_portCodes_meets hpl)
    (bandRectMod_refine_meets (w := w) hBR)
    (lcGlueBaseMod_refineTabs_meets hpl)
    (lcGlueBaseMod_nodeMask_meets hpl)
    (lcGlueBaseMod_edgeCellTab_meets hpl)

theorem lcGlueBaseMod_emitCell_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcEmitCell") ((lcEmitCellSpec w).withCost fun x _ =>
      lcEmitCellCost (x.cells.getD x.k emptyCell)) :=
  lcEmitCell_meets (get_proc hpl "lcEmitCell")
    (layerCopyOff_meets (get_proc hBL "bl.copyOff"))

theorem lcGlueBaseMod_packSphereWords_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lpPackSphereWords") ((lpPackSphereWordsSpec w).withCost fun x _ =>
      lpPackSphereWordsCost x.sp) := by
  have hcopy := layerCopyOff_meets (w := w)
    (get_proc hBL "bl.copyOff")
  have hpart := lpEmitEncPart_meets
    (get_proc hpl "lpEmitEncPart") hcopy
  have hcsr := lpEmitEncCsr_meets
    (get_proc hpl "lpEmitEncCsr") hpart
  have henc3 := lpEmitEnc3_meets (w := w)
    (get_proc hpl "lpEmitEnc3")
  have hcells := lpEmitSphereCells_meets
    (get_proc hpl "lpEmitSphereCells")
    (lcGlueBaseMod_emitCell_meets (w := w) hpl hBL)
  have hlook := lpChordLookup10Proc_meets (w := w)
    (get_proc hpl "lpChordLookup10Proc")
  have hrow := lpEmitRefRow_meets
    (get_proc hpl "lpEmitRefRow") hlook
  have hrefW := lpEmitRefWords_meets
    (get_proc hpl "lpEmitRefWords") hrow
  have hrefs := lpEmitSphereRefs_meets
    (get_proc hpl "lpEmitSphereRefs") hrefW
  exact lpPackSphereWords_meets
    (get_proc hpl "lpPackSphereWords")
    hpart henc3 hcells hrefs hcsr

end

end MinorDecomp
